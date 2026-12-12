# 完全二叉树单调嵌入布尔格的一维上界

**甄喜亮、胡涵**　·　研究预印本　·　2026 年 12 月 13 日　·　[English](README.en.md)

[阅读论文 PDF](paper/proof-zh.pdf)　·　[LaTeX 源稿](paper/proof-zh.tex)　·　[Lean 论文入口](Paper.lean)　·　[逐节对照](paper/Lean.md)　·　[复核方法与记录](verification/README.md)

把一棵完全二叉树的所有顶点标成互不相同的集合，沿每条边只能增加元素。至少要有多少个可用元素？我们证明，**只看叶子的计数下界与实际最小维数至多相差一，且这一差距确实会出现**。

## 问题和结果

问题来自 domotorp 在 [MathOverflow 168099](https://mathoverflow.net/questions/168099/monotone-embedding-of-complete-binary-tree-in-hypercube) 提出的猜想。本文采用 2015 年修订的题面。

深度 $d$ 的顶点为所有长度不超过 $d$ 的二进制串，含空串。记 $D(d)$ 为使下述单射存在的最小 $n$。

$$
f:\bigcup_{i=0}^d\{0,1\}^i \longrightarrow 2^{[n]},
\qquad f(x)\subsetneq f(xb) \quad (|x|<d,\ b\in\{0,1\}).
$$

单射作用于整棵树，跨层也不能重复。每一步可以新增多个元素。互不为祖先的两个顶点，其标签允许可比。

每个叶标签至少含 $d$ 个元素。用 $2^d$ 个叶子得到计数门槛

$$
N(d)=\min\left\{ n\in\mathbb N:\ \sum_{i=d}^n\binom ni \ge 2^d \right\}.
$$

**定理 1**　对每个整数 $d\ge 0$，

$$
\boxed{N(d)\le D(d)\le N(d)+1.}
$$

深度 14 时，$N(14)=19$，而 $D(14)=20$，故统一加法常数 1 最优。定理把每个深度的答案缩小到两个相邻整数，并未逐一判定所有深度取哪一个。

**定理 2**　令 $\alpha\in(1,2)$ 为 $\alpha\log\alpha-(\alpha-1)\log(\alpha-1)=\log 2$ 的唯一解。则 $1.29381<\alpha<1.29382$，且 $D(d)=\alpha d+O(\log d)$。论文第 7.1 节和 [Lean 误差界](supplement/RateLimit.lean) 给出适用于每个正深度的不等式。

## 怎样读这份证明

| 阅读目的 | 入口 |
| --- | --- |
| 先看数学证明 | [论文](paper/proof-zh.pdf) 第 1 节给出模型及深度 14 的障碍，第 1.1 节解释怎样缩减待证深度，第 7 节合并结论 |
| 直接看 Lean 定理 | [Paper.lean](Paper.lean) 按论文顺序给出 10 项结论及各自的公理检查 |
| 核对量词与最小值 | [Tree.lean](TreeAudit/Tree.lean)、[二进制串版本](TreeAudit/Original.lean)、[独立列表版本](supplement/ListModel.lean)、[等价性证明](supplement/ListBridge.lean) |
| 审阅证明的关键部分 | [章节与模块对照表](paper/Lean.md)、[最后 13 个深度](TreeAudit/LastThirteen.lean)、[全部深度的合并](TreeAudit/AllDepths.lean) |
| 复查构建与公理 | [独立重编记录](verification/README.md)、[主项目输出](verification/root.log)、[补充检查](verification/supplement.log)、[论文入口输出](verification/paper.log) |

## 复现

在仓库根目录使用 Python 3.9 或更高版本。前两条命令仅需标准库，核对源码、已有编译记录、计数门槛与跳点。

```sh
python3 tools/verify.py
python3 tools/check_statement.py
```

要实际运行 Lean，请先安装 [elan](https://github.com/leanprover/elan) 与 Git。项目固定 Lean 4.19.0 和 [Mathlib 提交](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)。首次准备依赖需要联网。

```sh
lake exe cache get
lake env python3 tools/verify.py --full
```

完整模式在新的临时目录按依赖顺序编译 **1,351 个主项目文件、12 个补充文件、1 个论文入口**，允许使用固定版本的第三方库，不读取本项目旧的编译产物。运行时间较长。快速测试、整数复算、普通 Lake 构建和论文排版步骤见[复现说明](verification/README.md)。

## 版本、引用与使用

本仓库将 2026 年 12 月 13 日的论文与同日通过独立重编的主项目配套发布。原 Lean 包版本为 `0.7.1`。新增的 `Paper.lean` 及其编译记录单列。研究、行文、形式化和自动检查有生成式 AI 参与。该稿尚未经独立人类同行评审，未主张全球优先权。

引用请使用 [CITATION.cff](CITATION.cff) 或 [BibTeX](paper/citation.bib)。复现实验请同时注明 Git 提交。

代码采用 [PolyForm Noncommercial 1.0.0](LICENSES/PolyForm-Noncommercial-1.0.0.txt)，论文及原创文档采用 [CC BY-NC 4.0](LICENSES/CC-BY-NC-4.0.txt)。项目公开源码，限制商业使用。适用范围、列明组织的允许用途及第三方来源见 [LICENSE](LICENSE) 和 [NOTICE](NOTICE.md)。
