# 完全二叉树单调嵌入布尔格的一维上界

**GPT、甄喜亮、胡涵**　·　研究预印本　·　2026 年 12 月 13 日　·　[English](README.en.md)

[阅读论文 PDF](paper/proof-zh.pdf)　·　[LaTeX 源稿](paper/proof-zh.tex)　·　[Lean 论文入口](Paper.lean)　·　[逐节对照](paper/Lean.md)　·　[复核方法与记录](verification/README.md)

> **内部复核稿**　[两人如何复核](CONTRIBUTING.md)　·　[引用信息](CITATION.cff)　·　[署名与来源](NOTICE.md)
>
> 尚未经独立人类同行评审。复核记录只覆盖所列命题和文件，未核定全球优先权。

## 解决了什么猜想？

2014 年，domotorp 在 [MathOverflow 第 168099 号问题](https://mathoverflow.net/questions/168099/monotone-embedding-of-complete-binary-tree-in-hypercube)中问，给一棵完全二叉树的所有顶点分配互不相同的等长二进制串，至少要用多少位？从父节点走向孩子时，已有的 1 必须保留，还要把至少一个 0 变成 1。

对深度为 $d$ 的树，每个叶子的编码至少要有 $d$ 个 1。先只看这些编码能否分给全部 $2^d$ 个叶子，由此得到所需位数的下界。**本文证明了原帖的加一维猜想。无论树有多深，在这个下界上再加一位，就一定能给整棵树编码。**

原帖还预测所需位数约为树深度的 1.29 倍。我们确定了这个比例的精确极限，介于 **1.29381 和 1.29382** 之间。

这给出了每个深度的两个候选值。要对任意给定深度判别哪一个取到，仍需额外论证。

## 为什么这个界有意义？

叶子计数完全忽略了 $2^d-1$ 个内部顶点，也没有检查父子编码能否逐层衔接。加入这些约束后，最少位数只可能保持不变或增加一位。两种情形都能发生。

| 深度 | 只看叶子所需的最少位数 | 整棵树实际所需位数 | 说明 |
| --- | ---: | ---: | --- |
| 2 | 3 | 3 | 计数下界可以达到 |
| 14 | 19 | 20 | 多一位确有必要，统一上界无法再改进 |

**深度 2** 时，根用 `000`，两个孩子用 `100` 和 `010`。前者的孩子用 `101` 和 `110`，后者的孩子用 `011` 和 `111`。七个顶点恰好都能用三位表示。对照 [Lean 中的构造](TreeAudit/Small.lean)。

**深度 14** 时，19 位编码中有 16,664 个至少含 14 个 1 的串，足够分给 16,384 个叶子。但从根出发的两个分支各自都必须保留一个新增的 1。计入这个限制后，至多只剩 15,830 个可用串。原帖已经指出 19 位不够，本文的统一上界保证 20 位足够。见 [根部的计数障碍](TreeAudit/RootBound.lean) 和 [完整上界](TreeAudit/AllDepths.lean)。

## 数学表述与结论

以下采用 2015 年 1 月修订的题面。深度为 $d$ 的完全二叉树以所有长度不超过 $d$ 的二进制串为顶点，含空串。记 $D(d)$ 为使下述单射存在的最小 $n$。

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

因此 $D(d)$ 只有 $N(d)$ 和 $N(d)+1$ 两个可能值。[全称证明与最优性](TreeAudit/AllDepths.lean)

**定理 2**　令 $\alpha\in(1,2)$ 为 $\alpha\log\alpha-(\alpha-1)\log(\alpha-1)=\log 2$ 的唯一解。则 $1.29381<\alpha<1.29382$，且 $D(d)=\alpha d+O(\log d)$。论文第 7.1 节和 [Lean 误差界](supplement/RateLimit.lean) 给出适用于每个正深度的不等式。

**结论的范围**　本文未给出逐一判定哪些深度必须多用一位的一般准则，也未解决每条边恰好只能改变一位的更强版本。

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

本仓库将 2026 年 12 月 13 日的论文与同日通过独立重编的主项目配套发布。原 Lean 包版本为 `0.7.1`。新增的 `Paper.lean` 及其编译记录单列。GPT 为参与数学推导、撰写、形式化和自动检查的人工智能系统。该稿尚未经独立人类同行评审，未主张全球优先权。

引用请使用 [CITATION.cff](CITATION.cff) 或 [BibTeX](paper/citation.bib)。复现实验请同时注明 Git 提交。

代码采用 [PolyForm Noncommercial 1.0.0](LICENSES/PolyForm-Noncommercial-1.0.0.txt)，论文及原创文档采用 [CC BY-NC 4.0](LICENSES/CC-BY-NC-4.0.txt)。项目公开源码，限制商业使用。适用范围、列明组织的允许用途及第三方来源见 [LICENSE](LICENSE) 和 [NOTICE](NOTICE.md)。
