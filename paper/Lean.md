# 论文与 Lean 证明对照

**GPT、甄喜亮、胡涵**　·　[论文 PDF](proof-zh.pdf)　·　[源码](proof-zh.tex)　·　[Lean 入口](../Paper.lean)　·　[复编步骤](../verification/README.md)

[Paper.lean](../Paper.lean) 将论文的两条定理、几个特例和等价表述按阅读顺序列出。要审查核心上界，可以直接从 [AllDepths.lean](../TreeAudit/AllDepths.lean) 的 `one_extra` 进入，再向前追到 [Exhaustion.lean](../TreeAudit/Exhaustion.lean) 的 `sufficient`。后者列出合并全称命题仍需的有限条件。

## 原题与结论

[原帖](https://mathoverflow.net/questions/168099/monotone-embedding-of-complete-binary-tree-in-hypercube)中的加一维猜想对应下表第一行。第二行给出这一维确有必要的例子。最后一行把原帖的近似比例写成可验证的极限及误差界。

| 数学问题 | 论文的回答 | [Paper.lean](../Paper.lean) 中的定理 |
| --- | --- | --- |
| 叶子计数下界再加一维，能否容纳满足全部约束的整棵树？ | 对任意深度都足够 | `original_question`、`dimension_bounds` |
| 能否对所有深度都省掉这一维？ | 深度 14 的叶计数下界为 19，实际需要 20 | `sharp_example`、`optimal_constant` |
| $D(d)/d$ 是否趋于约 1.29 的常数？ | 趋于熵方程在 $(1,2)$ 中的唯一根，介于 1.29381 与 1.29382 之间 | `unique_root`、`asymptotic_constant`、`remainder` |

## 1　模型与定理

| 论文记号或陈述 | Lean 中的对象 | 检查重点 |
| --- | --- | --- |
| $T_d$、$2^{[n]}$ | [Word、Cube、IsLabelling](../TreeAudit/Tree.lean) | `step` 为真包含，`inj` 与 `sep` 共同排除同层及跨层碰撞 |
| $N(d)$、$D(d)$ | [threshold、dimension](../TreeAudit/Tree.lean) | 两者均为最小值。正容量已蕴含 $d\le n$ |
| 用一个函数标记所有顶点 | [Original.equivalent](../TreeAudit/Original.lean) | 转为布尔串后，每一位既有的 1 必须保留，至少有一个新 1 |
| 定理 1 与最优常数 | [all_depths、optimal_slack、binary_form](../TreeAudit/AllDepths.lean) | `one_extra` 以正深度陈述，`all_depths` 补上 $d=0$ |
| 独立的原题表述 | [ListModel](../supplement/ListModel.lean) → [ListBridge](../supplement/ListBridge.lean) → [FinalComparison](../supplement/FinalComparison.lean) | 用列表拼接描述孩子，逐位比较并另计 1 的个数，同时陈述两个最小值 |
| 另一种集合表述 | [RegistryCheck](../supplement/RegistryCheck.lean) | 证明最小计数门槛加一维可嵌入的表述与上界等价 |

## 2–6　上界的构造

若 $N(d+1)=N(d)+1$，在一侧子树删除共同坐标可把 $d+1$ 的结论传到 $d$。见 [Subtree.prune 和 transfer](../TreeAudit/Subtree.lean)。因此，在一个右端已经解决的区间中，只需直接处理满足 $N(d+1)>N(d)+1$ 的深度。论文称其为跳点。

| 章节 | 深度 | 从这里进入 |
| --- | --- | --- |
| §2 | 1–56 | [RootPair.compress](../TreeAudit/RootPair.lean) 把扩展表接入后段树。[BlockSound](../TreeAudit/BlockSound.lean) 说明分块检查的可靠性。[T16Range](../TreeAudit/T16Range.lean) 与 [T19Range](../TreeAudit/T19Range.lean) 合并小树 |
| §3.1–3.15 | 57–286 内的 68 个跳点 | [Rounding](../TreeAudit/Rounding.lean)、[Hall](../TreeAudit/Hall.lean)、[GridVerify](../TreeAudit/GridVerify.lean)。例子可从 [Proved70](../TreeAudit/Proved70.lean) 回读 [Fixed70](../TreeAudit/Fixed70.lean) 和 [Init70](../TreeAudit/Init70.lean) |
| §4 | 上一行中的 60、63 | [TauCoupling](../TreeAudit/TauCoupling.lean)、[TauJensen](../TreeAudit/TauJensen.lean)、[TauVerify](../TreeAudit/TauVerify.lean)。深度 60 另用 [MomentNeighbors](../TreeAudit/MomentNeighbors.lean)、[Terminal60](../TreeAudit/Terminal60.lean)。结论见 [Proved60](../TreeAudit/Proved60.lean)、[Proved63](../TreeAudit/Proved63.lean) |
| §5 | 287–499 内的 62 个跳点 | [BatchSelection](../TreeAudit/BatchSelection.lean) 选取证书，[BatchDepth](../TreeAudit/BatchDepth.lean) 导出上界，[PeakCoverage](../TreeAudit/PeakCoverage.lean) 检查覆盖 |
| §5.3–5.4 | 500–12,699 | [500–699](../TreeAudit/LineDepth.lean)、[700–1,009](../TreeAudit/CompactDepth.lean)、[1,010–1,899](../TreeAudit/LowerDepth.lean)、[1,900–12,699](../TreeAudit/MiddleDepth.lean) |
| §6.1–6.8 | $d\ge 12700$ | [Bands](../TreeAudit/Bands.lean) 选参数，[LongFees](../TreeAudit/LongFees.lean) 给出末层在内的费用界，[LongSuccess](../TreeAudit/LongSuccess.lean) 核验预算，[LargeDepth](../TreeAudit/LargeDepth.lean) 得到统一嵌入 |

[FirstGroup](../TreeAudit/FirstGroup.lean)、[MiddleGroup](../TreeAudit/MiddleGroup.lean)、[LastGroup](../TreeAudit/LastGroup.lean) 汇集 30、19、19 个定深度证明。[Coverage.sweep](../TreeAudit/Coverage.lean) 与 [Exhaustion.checked](../TreeAudit/Exhaustion.lean) 检查区间中每个需要直接证明的深度。附录 A 给出两张完整清单。

### 最后 13 个深度

[LastThirteen.all](../TreeAudit/LastThirteen.lean) 单独汇集下面 13 项，方便集中审阅。它们已经包含在第 3 节覆盖的区间中。

- 11 个直接构造分别见 [70](../TreeAudit/Proved70.lean)、[73](../TreeAudit/Proved73.lean)、[76](../TreeAudit/Proved76.lean)、[80](../TreeAudit/Proved80.lean)、[83](../TreeAudit/Proved83.lean)、[87](../TreeAudit/Proved87.lean)、[90](../TreeAudit/Proved90.lean)、[93](../TreeAudit/Proved93.lean)、[97](../TreeAudit/Proved97.lean)、[100](../TreeAudit/Proved100.lean)、[107](../TreeAudit/Proved107.lean)。
- 由深度 80、87 限制子树得到深度 79、86，分别使用 105、114 维。计数门槛见 [Cutoffs](../TreeAudit/Cutoffs.lean)。
- [RootBound](../TreeAudit/RootBound.lean) 利用根的两条边证明深度 87 的下界。[Depth97](../TreeAudit/Depth97.lean) 利用前两层再排除一类叶标签。结合上界得到 $D(87)=115$ 与 $D(97)=128$。

## 7　合并、最优性与极限

[Acceptance.lean](../Acceptance.lean) 逐项要求具体类型，检查任意深度与任意满足计数门槛的维数。[Sharp](../TreeAudit/Sharp.lean) 和 [Small](../TreeAudit/Small.lean) 给出最优性所需的深度 14 实例。[TraceAudit](../supplement/TraceAudit.lean) 从主定理的证明项追踪有限证书的实际依赖。

[RateBase](../supplement/RateBase.lean) 用整数幂夹住熵方程的根。[RateBinomial](../supplement/RateBinomial.lean) 对二项式展开的最大项作估计。[RateLimit](../supplement/RateLimit.lean) 结合定理 1，给出对所有 $d>0$ 的误差界

$$
0\le \frac{D(d)}d-\alpha\le \frac3d+\frac{\log d}{d\log 2}.
$$

[Paper.unique_root、asymptotic_constant、remainder](../Paper.lean) 对应根的唯一性、极限与上述显式余项。[公理输出](../verification/paper.log) 列出这三个结论和其他七个结论各自依赖的公理。

论文给出数学论证和证书的读法。有限表、整数常量和逐项不等式以对应 Lean 源文件为准。Lean 内核检查形式化陈述的证明项，论文文字与原题的对应仍需读者核阅。
