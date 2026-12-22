# 核验范围与复现 / Verification and reproduction

## 阅读顺序

先看两篇 PDF 的第 2 页，再看第 13 节。定理 1.3 给出带条件的算法。实际核对时，先看第 6.1 节的假设，再看 [Lean 最终声明](lean/UnitSquare/Reduction.lean) 的参数。

| 论文部分 | Lean 中已证明的内容 | 仍须通过正文或外部数学处理的输入 |
| --- | --- | --- |
| §1 | [实平面等价、排除顶点及零距离](lean/UnitSquare/Distance.lean) | 无额外数学假设 |
| §§3–4 | [29 层有理数界](lean/UnitSquare/JetBounds.lean) 和 [逐层交数的数值推演](lean/UnitSquare/Intersections.lean) | 截面构造、局部交数、Bézout 递推、一般纤维与提升的几何估计 |
| §§7、13 | [本原高斯坐标](lean/UnitSquare/Gaussian.lean)、[范数平方与精确公分母](lean/UnitSquare/NormSquare.lean)、[清分母](lean/UnitSquare/Clear.lean)、[有界搜索](lean/UnitSquare/Box.lean) | 此处等价与整除证明无额外数学假设 |
| §§7–12 | [常数递推、高度差额和吸收、例外族有限性](lean/UnitSquare/Height.lean) | 产生低高度方程、曲线下降、上下接触估计。有限性推论还需要总次数界 |
| §13 | [有限主部与扭子类](lean/UnitSquare/Descent.lean)、[秩零判定](lean/UnitSquare/Rank.lean)、[交织搜索](lean/UnitSquare/Decision.lean) | 固定层下降、Selmer 群阶公式、参数化和挠点计算等子程序及其数学规格 |
| §13 | [汇总定理](lean/UnitSquare/Reduction.lean) | 另需给出分量名单、正规化及曲线算法资料 |

**正文引用的外部定理与本仓库的 Lean 核验范围不同。** 正文第 13 节由 OpenAI 预印本的[定理 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L168-L179) 推出所需的主部有限性。配套 Lean 代码仍以主部有限性为参数，未导入该定理的证明，也未形式化第 6 节的单目标阻碍。几何和算术输入以具体的前提和结构体现。所给的名单接口采用每条分量各自的光滑开集，容许重复计算其他分量上的同一点。有限盒搜索使用整数运算。对第 12 节定义的巨大界直接求值会耗尽实际资源，请勿执行。

## Checked statements and remaining inputs

The Lean companion verifies selected parts of the two manuscripts. In particular it proves the equivalence with the real-plane problem, the primitive Gaussian representation, the exact norm-square identities, a finite integer search with its specification, the numerical intersection and volume calculations, the height absorption, and the scheduling and termination arguments with their indicated inputs.

The final declaration is `UnitSquare.Reduction.conditional_decision`. The four explicit mathematical hypotheses are `LowEquationInput`, `CurveDescentInput`, `UpperContactInput` and `LowerContactInput`. A further argument of type `Family` supplies an exhaustive list of the relevant components and the data needed to run the individual curve procedures. The constructors of `Method` distinguish local failure, a conic, a torsor without rational deleted points, and a pointed genus-one curve. In the torsor case, `TorsorTest.spec` identifies the nonempty Selmer set with divisibility in Sha. In the pointed case, `OrderFormula` expresses the cardinality obtained from the Kummer exact sequence. The code takes primary finiteness as a parameter. Section 13 of the manuscripts derives it from [OpenAI’s Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L168-L179). The companion does not import that proof.

The companion does not implement the geometric enumeration, the descent software, or the proof of the one-target obstruction. No unconditional yes or no value has been computed. Axioms reported by Lean and mathematical hypotheses supplied as theorem arguments should be distinguished. The latter are visible at the end of the [audit output](checks/lean-audit.txt).

## Reproduce the Lean checks

Lean 4.36.0 is pinned in [lean-toolchain](lean/lean-toolchain). Mathlib is pinned at [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In a fresh checkout with Lean and Lake available, run the following from the repository root.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The review build used an isolated copy of these files and an existing local dependency cache. All nine dependency revisions were checked against the manifest. The final build used Lake with warnings treated as errors. [Audit.lean](lean/Audit.lean) prints the dependencies of 25 named declarations, displays the hypotheses of the final theorem and exercises a small box and a delayed two-way search. The only reported foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. There are no proof holes or project-defined axioms. The local cache and compiled objects are excluded from this directory.

本次在隔离副本中使用已有的依赖缓存，逐个核对了九个依赖版本，并比较了最终交付源码与测试副本的文件哈希。构建将警告视为错误。25 项声明的依赖检查只出现 Lean 的标准基础公理。最后的 `#check` 同时打印未消去的数学前提。脚本里的小规模运行只用于检查程序行为。

## Exact arithmetic

From the repository root, Python 3.10 or later suffices. There are no third-party Python dependencies.

```sh
python checks/jet_bounds.py
```

The script checks the three rational intervals in Section 3, a uniform error estimate and all 29 intersection ratios in Section 4. The unique maximum occurs at codimension 28. The upper bound concerns the sum of projective degrees, not a point height.

## Rebuild the manuscripts

The PDFs were compiled from the source in [paper](paper/) using Tectonic 0.17.0 with its XeTeX engine. A XeLaTeX distribution with the listed packages can also be used. The Chinese edition names the Windows fonts SimSun, KaiTi and Microsoft YaHei in the preamble. If compiling on a different platform, substitute available CJK fonts. Pagination can change. The distributed PDFs are ready to read.

```sh
cd paper
tectonic -X compile --reruns 2 main-en.tex
tectonic -X compile --reruns 2 main-zh.tex
```

中文源文件为 UTF-8。编译需要 xeCJK 和相应字体，其他系统可在开头替换字体。两版均包含文献表，不依赖外置 BibTeX 数据库。正文引用外部预印本的行号对应链接中固定的 Git 提交。
