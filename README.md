<p align="center">
  <b>English</b> · <a href="./README.zh-CN.md">简体中文</a>
</p>

# Sharp PSD Landscape V4 · Lean 4 Formal Verification

[Original manuscript](paper/sharp_psd_landscape_v4.tex) · [Item-by-item correspondence table](VERIFICATION.md) · [Lean entry point](SharpPSD.lean) · [Full verification log](VERIFY.log) · [File checksums](SHA256SUMS)

## Verification summary

This project covers the 12 numbered mathematical results of V4, the associated definitions and unnumbered corollaries, and the Hessian characteristic polynomials and multiplicities of the two frameworks in Appendix A. It builds on general proofs from the older `SDP/formalization` workspace, supplemented and re-checked against the current TeX version. The source package can be used as a standalone Lake project.

| Check | Result |
|---|---|
| Build from source after extraction | Lean 4.36.0, 46 proof modules plus 1 aggregate entry point |
| Transitive axiom audit | Audits **1,474** distinct project declarations, including **1,277** theorem-type declarations; the only allowed dependencies are `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay | All 47 modules pass individually. Automatically generated auxiliary theorems are counted in the module entries; after deduplication by name, the count matches the axiom audit |
| Key conclusions | [Audit.lean](Audit.lean) lists the axiom dependencies of 119 declarations separately. The proof sources contain no `sorry`, `admit`, or newly added axioms |

Declaration counts here include auxiliary theorems generated automatically by Lean. For the number of results in the paper, see the [item-by-item correspondence table](VERIFICATION.md). The SHA-256 of the original manuscript is `E9E0D1DAD78207015BAD6B7EF8B9255ACE21D81DE6F1B8488AE8B1D339A3D225`.

## How to re-verify

After installing Git and elan, run the following commands in the extracted project directory. The first run requires network access to fetch the pinned toolchain, Mathlib, and the dependency cache. The package contains no build artifacts or dependency repositories.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

On Windows with PowerShell 7, you can also run `./Verify.ps1 -FetchCache -Replay`. If a matching local Mathlib repository and build cache are already available, the commands used for this verification are as follows. Replace the example path with a path on your machine.

```powershell
./Verify.ps1 -MathlibCheckout 'C:/path/to/mathlib4-4.36.0' -Replay
```

[Verify.ps1](Verify.ps1) compares the commit of every dependency in [lake-manifest.json](lake-manifest.json) and checks whether tracked files have been modified. Local override configuration is written only to `.lake/`. Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This re-verification started from an empty project build directory and reused precompiled external dependencies.

[Replay.lean](Replay.lean) uses `Lean.Kernel.Environment.replay` shipped with Lean 4.36. Starting from an environment containing only external dependencies, it replays the constants of project modules one by one in import order, including private ones. The script also checks that every name has entered the kernel environment and rejects new axioms as well as unsafe or partial constants in the project. This avoids the abnormal exit that occurs when `leanchecker --verbose SharpPSD` loads the whole package in parallel on Windows. The audit and replay cover this project only; the Lean and Mathlib dependencies use the pinned versions.

## How to read and reuse

Use `import SharpPSD` in this project to import all results. You can inspect the following declarations in a new Lean file.

```lean
import SharpPSD
#check SharpPSD.curvature_bound
#check SharpPSD.strict_local_bound
#check SharpPSD.equality_classification
#check SharpPSD.Spherical.general_infimum
#check SharpPSD.simplex_hessian_charpoly
#print axioms SharpPSD.fourth_hessian_charpoly
```

- Rows and columns are represented by arbitrary finite types, corresponding to n and k, respectively. Real matrices with the usual Frobenius pairing are used. `slack` is defined as D−Q, and `hessianForm` already includes the coefficient −2.
- `ConcaveAt` requires an upper bound on the full Hessian quadratic form for every tangent vector. Equality at the largest eigenvalue is represented jointly by a bound over the entire tangent space and a nonzero eigenvector attaining equality. `StrictLocalMaxModulo` excludes points with equal value outside the right orthogonal orbit in a relative neighborhood of the feasible set.
- For `Spherical.general_infimum` and `width_two_infimum`, the parameter `useSDP = true` uses SDP as the denominator, while `false` uses the binary optimum OPT as the denominator. `valid` requires all projections to be nonzero. Width-two boundary cuts are treated as one-sided limits.

## Differences in proof strategy from the original manuscript

- For Theorem 2.3, a finite spherical fourth-moment design is used over all coordinates of the perturbation matrix; positive and negative step lengths are merged and radicals are rationalized, directly proving strict positivity of the fourth-order gain.
- For Corollary 2.4, a column of zeros is appended to the optimal Gram factor, and tangential tests construct a diagonal dual solution attaining the optimum. The rank argument uses the image space and complement of a linear map, retaining the zero-row case.
- The spherical integral in Proposition 5.2 is obtained by radial integration. Compactness is handled by constructing, via finite covers and orthogonal transformations, frames satisfying the fourth-moment conditions, yielding finite instances to arbitrary accuracy.
- Appendix A uses a characteristic-polynomial identity for rectangular products to connect the transfer operator to the Hessian on the entire tangent space; it remains valid even when eigenvalues coincide.

The formalization targets the mathematical results stated in the paper. The correspondence between the original text and the Lean propositions is documented in the item-by-item correspondence table; literature attribution, related-work reviews, and algorithmic background are not machine-certified.
