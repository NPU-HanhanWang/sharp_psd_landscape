<p align="center">
  <a href="./README.md">English</a> · <b>简体中文</b>
</p>

# Sharp PSD Landscape V4 · Lean 4 形式化验证

[原稿](paper/sharp_psd_landscape_v4.tex) · [逐项对照表](VERIFICATION.md) · [Lean 入口](SharpPSD.lean) · [完整复验日志](VERIFY.log) · [文件校验值](SHA256SUMS)

## 验证结论

本工程覆盖 V4 的 12 项编号数学结果、相关定义与非编号推论，以及附录 A 中两类框架的 Hessian 特征多项式和重数。使用工作区旧版 `SDP/formalization` 的通用证明作为基础，按本次 TeX 版本补充和复核。源码包可以作为独立 Lake 工程使用。

| 检查 | 结果 |
|---|---|
| 解压后从源码构建 | Lean 4.36.0，46 个证明模块，另有 1 个汇总入口 |
| 传递公理审计 | 审计 **1,474** 个不同的项目声明，含 **1,277** 个 theorem 类型声明，允许的依赖只有 `propext`、`Classical.choice`、`Quot.sound` |
| 内核回放 | 47 个模块逐个通过。重复生成的辅助定理计入模块条目数，按名称去重后与公理审计数量相同 |
| 关键结论 | [Audit.lean](Audit.lean) 单独列出 119 项声明的公理依赖。证明源码没有 `sorry`、`admit` 或新增公理 |

这里的声明统计包含 Lean 自动生成的辅助定理。论文的结果数量见[逐项对照表](VERIFICATION.md)。原稿 SHA-256 为 `E9E0D1DAD78207015BAD6B7EF8B9255ACE21D81DE6F1B8488AE8B1D339A3D225`。

## 如何复验

安装 Git 与 elan 后，在解压得到的工程目录执行以下命令。首次运行需联网获取固定版本工具链、Mathlib 和依赖缓存。包内不含编译产物或依赖仓库。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

使用 Windows 上的 PowerShell 7 时，也可执行 `./Verify.ps1 -FetchCache -Replay`。已有匹配的本地 Mathlib 仓库和编译缓存时，本次采用的命令如下。请将示例路径替换为本机路径。

```powershell
./Verify.ps1 -MathlibCheckout 'C:/path/to/mathlib4-4.36.0' -Replay
```

[Verify.ps1](Verify.ps1) 会比对 [lake-manifest.json](lake-manifest.json) 中每个依赖的提交并检查被跟踪的文件是否改动。本地覆盖配置只写入 `.lake/`。Mathlib 锁定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本次复验从空的项目构建目录开始，复用了已编译的外部依赖。

[Replay.lean](Replay.lean) 使用 Lean 4.36 自带的 `Lean.Kernel.Environment.replay`。它从仅加载外部依赖的环境开始，按导入顺序逐个回放工程模块的常量，包含私有部分。脚本还检查每个名字都已进入内核环境，并拒绝项目中的新公理、unsafe 或 partial 常量。此做法避免 Windows 上 `leanchecker --verbose SharpPSD` 一次并行加载整包时出现的异常退出。审计和回放的范围为本项目，Lean 与 Mathlib 依赖沿用锁定版本。

## 如何阅读和复用

在本项目中用 `import SharpPSD` 导入全部结论。可以在新的 Lean 文件中查看以下声明。

```lean
import SharpPSD
#check SharpPSD.curvature_bound
#check SharpPSD.strict_local_bound
#check SharpPSD.equality_classification
#check SharpPSD.Spherical.general_infimum
#check SharpPSD.simplex_hessian_charpoly
#print axioms SharpPSD.fourth_hessian_charpoly
```

- 行和列以任意有限类型表示，分别对应 n 和 k。采用实矩阵与通常的 Frobenius 配对。`slack` 定义成 D−Q，`hessianForm` 已经包含系数 −2。
- `ConcaveAt` 对每个切向量要求完整 Hessian 二次型上界。最大特征值的等号用全切空间上界和一个非零等号特征向量共同表示。`StrictLocalMaxModulo` 在可行集的相对邻域中排除右正交轨道之外的等值点。
- `Spherical.general_infimum` 和 `width_two_infimum` 的参数 `useSDP = true` 以 SDP 为分母，`false` 以二元最优值 OPT 为分母。`valid` 要求所有投影非零。宽二边界切割按单侧极限处理。

## 与原稿的证明路线差异

- 定理 2.3 在扰动矩阵的全部坐标上采用有限球面四阶矩设计，合并正负步长并有理化根式，直接证明四阶增益的严格正性。
- 推论 2.4 给最优 Gram 因子补一列零，用切向测试构造达到最优值的对角对偶解。秩论证使用线性映射的像空间和补空间，保留了零行情形。
- 命题 5.2 的球面积分通过径向积分求得。紧性通过有限覆盖和正交变换构造满足四阶矩的框架，给出任意精度的有限实例。
- 附录 A 用矩形乘积的特征多项式恒等式将转移算子连接到整个切空间的 Hessian，在特征值重合时仍适用。

形式化的对象是论文陈述的数学结果。原文与 Lean 命题的对应由逐项对照表说明，未对文献归属、相关工作综述或算法背景作机器认证。
