# Four rational distances to a unit square
## 单位正方形的四有理距离问题

**GPT · Zhang Yuchi**  
Review draft · Revised 2026-12-22 · 修订稿，供审核

[English PDF](Four-rational-distances-en.pdf) · [中文 PDF](四有理距离问题-中文.pdf) · [English TeX](paper/main-en.tex) · [中文 TeX](paper/main-zh.tex) · [Lean](lean/UnitSquare.lean) · [核验说明 / Verification](VERIFICATION.md)

## 论文证明到哪里

**原题尚无存在性判决。** 研究对象是整个实平面，到单位正方形四个顶点的距离都属于有理数的点。正文第 1 节依次给出三个定理，第 13 节给出算法及终止性证明。

| 定理 | 结论 | 所用假设 |
| --- | --- | --- |
| 1.1 | 带号距离曲面上，进入指定开集且正规化亏格至多一的全部几何整曲线，其射影次数总和小于 $10^{93}$。给出列举方法。 | 几何论证无条件 |
| 1.2 | 每个候选点的对数高度受第 12 节的显式整数界控制，或者带号距离落在固定的有理定义低亏格分量的光滑部分。 | 第 6 节单目标有限阻碍及数值阈值 |
| 1.3 | 一套保证有限步终止的存在性判定算法。 | 同定理 1.2。亏格一情形引用 OpenAI 的有限性定理 |

高度界远超实际可搜规模。尚未穷尽整数盒或列完低亏格曲线。

本次修订直接引用 OpenAI 2026 年 12 月 19 日预印本的[定理 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L168-L179)。每条亏格一正规化的雅可比簇 $J$ 都是有理数域上的阿贝尔簇，故其 Tate–Shafarevich 群有限。设 $m$ 为有理超平面截面拉回到正规化后的次数。扭子检验只用到 $p\mid m$ 的主部，秩零检验只用到二主部。定理 1.3 无需另设主部有限性，也无需假设 BSD 猜想成立。第 6 节的单目标阻碍及其阈值仍是独立假设。

第 13.6 节另给较短推导，用所引预印本的完整有效 Vojta 定理 A 代替第 6 节的算术输入及其后的高度递推。两条路线的外部依赖均在文中标明。

## What the paper proves

The question concerns the entire real plane. **We have not determined whether a point exists.** The first theorem gives an unconditional geometric degree bound and an enumeration procedure. The second gives an explicit logarithmic height outside the smooth parts of low-genus components defined over the rationals, assuming the finite obstruction stated in Section 6. The third gives a terminating decision algorithm under the same hypothesis. The genus-one step now cites the finiteness theorem below, which supplies the required primary finiteness without recourse to the Birch–Swinnerton-Dyer conjecture.

Section 13.6 gives a separate reduction using the effective Vojta theorem stated in the cited preprint. Neither route is a practical exhaustive search. The exact rational calculations, the Lean statements and the scope of what has been checked are described in [VERIFICATION.md](VERIFICATION.md).

### External mathematical inputs

- The main arithmetic input is a specialization of the [one-target obstruction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1345-L1409) with [explicit thresholds](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2795-L2814). The manuscripts treat this as a hypothesis. The alternate argument cites [Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L284).
- OpenAI, [Finiteness of Tate–Shafarevich groups of abelian varieties over number fields, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L168-L179) (December 19, 2026). Applied to each genus-one Jacobian over $\mathbb{Q}$, it gives finiteness of the whole group. Both routes use this result.
- For the computability of descent at each fixed level, see Michael Stoll, [Rational points on curves, Sections 1.4–1.5](https://mathe2.uni-bayreuth.de/stoll/papers/JA2009-paper.pdf#page=3). The algorithm does not need a known bound for the order of the Tate–Shafarevich group.

### Contributions and disclosure

GPT is an AI system. GPT carried out most of the research and drafted both language versions. Zhang Yuchi proposed the problem and directed the research priorities. The draft is for subsequent human review.

第一作者 GPT 为人工智能系统。数学研究和两版论文的撰写主要由 GPT 完成。Zhang Yuchi 提出问题并指导研究重点。本文供后续人工审核。
