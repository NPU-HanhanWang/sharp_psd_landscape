[CmdletBinding()]
param(
    [string]$MathlibCheckout,
    [switch]$FetchCache,
    [switch]$Replay
)

$ErrorActionPreference = 'Stop'

function Invoke-LakeStep {
    param([string[]]$Arguments)

    & lake @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "lake $($Arguments -join ' ') exited with code $LASTEXITCODE."
    }
}

Push-Location -LiteralPath $PSScriptRoot
try {
    $lakeOptions = @()
    if ($MathlibCheckout) {
        $checkout = (Resolve-Path -LiteralPath $MathlibCheckout).ProviderPath
        $lock = Get-Content -Raw -LiteralPath 'lake-manifest.json' | ConvertFrom-Json
        $entries = [System.Collections.Generic.List[hashtable]]::new()
        foreach ($package in $lock.packages) {
            $directory = if ($package.name -eq 'mathlib') {
                $checkout
            } else {
                Join-Path (Join-Path $checkout '.lake/packages') $package.name
            }

            # Two-way ancestry tests commit equality without parsing Git output.
            & git --no-optional-locks -C $directory merge-base --is-ancestor HEAD $package.rev
            $headInLockedHistory = $LASTEXITCODE -eq 0
            & git --no-optional-locks -C $directory merge-base --is-ancestor $package.rev HEAD
            if (-not $headInLockedHistory -or $LASTEXITCODE -ne 0) {
                throw "$($package.name) requires commit $($package.rev)."
            }
            & git --no-optional-locks -C $directory diff --no-ext-diff --quiet HEAD --
            if ($LASTEXITCODE -ne 0) {
                throw "Use a clean tracked checkout for $($package.name)."
            }

            $entries.Add(@{
                type = 'path'
                name = $package.name
                scope = $package.scope
                inherited = $package.inherited
                configFile = $package.configFile
                manifestFile = $package.manifestFile
                dir = $directory.Replace('\', '/')
            })
        }
        New-Item -ItemType Directory -Path '.lake' -Force | Out-Null
        $override = '.lake/verify-packages.json'
        @{version = $lock.version; packages = @($entries)} |
            ConvertTo-Json -Depth 8 | Set-Content -LiteralPath $override -Encoding utf8NoBOM
        $lakeOptions += "--packages=$override"
    }

    if ($FetchCache) {
        Invoke-LakeStep ($lakeOptions + @('exe', 'cache', 'get'))
    }
    Write-Host 'Build'
    Invoke-LakeStep ($lakeOptions + @('build'))

    Write-Host 'Transitive axiom audit'
    Invoke-LakeStep ($lakeOptions + @('env', 'lean', 'Audit.lean'))

    if ($Replay) {
        Write-Host 'Kernel replay'
        Invoke-LakeStep ($lakeOptions + @('env', 'lean', '--run', 'Replay.lean'))
    }
} finally {
    Pop-Location
}
