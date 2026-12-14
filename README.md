# 完全二叉树单调嵌入布尔格的一维上界

**GPT、甄喜亮、胡涵**　·　研究预印本　·　2026 年 12 月 13 日　·　[English](README.en.md)

[论文 PDF](paper/proof-zh.pdf)　·　[LaTeX 源稿](paper/proof-zh.tex)　·　[Lean 主定理](Paper.lean)　·　[论文与证明对照](paper/Lean.md)　·　[复现指南](verification/README.md)

**商业使用须事先取得授权。** [申请商业授权](COMMERCIAL.md)　·　[非商业使用条款](LICENSE)

给一棵完全二叉树的每个顶点分配一个二进制串，所有串等长且互不相同。从父节点走到孩子时，已有的 1 必须保留，还要把至少一个 0 变成 1。**一棵深度为 $d$ 的树，最少需要多少位？**

2014 年，domotorp 在 [MathOverflow 第 168099 号问题](https://mathoverflow.net/questions/168099/monotone-embedding-of-complete-binary-tree-in-hypercube)中提出了一个猜想。先只看叶子，算出容纳所有叶子至少需要多少位。在这个下界上再加一位，是否一定能给整棵树编码？

本文证明，**对所有深度，多一位总是足够，有时也确实必要。** 原帖还预测所需位数约为树深度的 1.29 倍。本文确定了这个比例的极限，介于 1.29381 和 1.29382 之间。

## 为什么只差一位值得关注

从根到叶要走 $d$ 步，因此每个叶子的编码至少含有 $d$ 个 1。要让所有叶子互不相同，这样的串就得至少有 $2^d$ 个。但这种计数忽略了全部 $2^d-1$ 个内部顶点，也没有考虑同一分支上的后代必须继承哪些位。

定理把这些约束带来的额外代价限制在一位以内。无论树有多深，计算一个二项式和，就能把最小位数缩小到两个相邻整数。

| 树的深度 | 叶子数 | 叶子计数下界 | 整棵树的最小位数 |
| ---: | ---: | ---: | ---: |
| 2 | 4 | 3 | 3 |
| 14 | 16,384 | 19 | 20 |

### 深度 2 时，三位就够

```text
          000
        /     \
      100     010
     /   \   /   \
   101  110 011  111
```

七个编码互不相同。沿最右侧的边从 `010` 到 `111`，一次新增了两个 1，符合原题允许跳层的规则。[查看这个构造的 Lean 证明](TreeAudit/Small.lean)

### 深度 14 时，为什么 19 位不够

19 位串中有 16,664 个至少含 14 个 1，比叶子数还多 280 个。问题出在根的两条边上。

在这两条边上各选一个由 0 变成 1 的位置。每片叶子都属于其中一个分支，因此在选出的位置中至少有一个必须为 1。如果两个位置不同，恰有 834 个候选串在这两位上全为 0。若两个位置重合，排除的候选串只会更多。去掉它们，至多剩下 **15,830 个**，少于所需的 **16,384 个**。

原帖已经指出这一障碍。本文的统一上界进一步保证 20 位足够，因此这个例子也说明加一维的常数最优。[根部计数](TreeAudit/RootBound.lean) · [全深度上界](TreeAudit/AllDepths.lean)

## 定理与适用范围

把二进制串看作所有取值为 1 的位置组成的集合。记 $D(d)$ 为使整棵树能单射到 $n$ 元集的幂集、并使每个孩子的标签严格包含父标签的最小 $n$。不同层的顶点也不能共用标签。互不为祖先的顶点，其标签允许有包含关系。

记 $N(d)$ 为叶子计数给出的最小位数。

```math
N(d)=\min\left\{n\in\mathbb{N}:\sum_{i=d}^{n}\binom{n}{i}\ge 2^d\right\}.
```

**定理 1　最优的一维上界。** 对每个整数 $d\ge 0$，都有

```math
N(d)\le D(d)\le N(d)+1.
```

**定理 2　渐近比例。** 设 $\alpha$ 是下式在区间 $(1,2)$ 内的唯一解。

```math
\alpha\log\alpha-(\alpha-1)\log(\alpha-1)=\log 2.
```

则 $D(d)=\alpha d+O(\log d)$。随着树的深度增加，最小位数与深度之比趋于 $\alpha$。[显式误差界](supplement/RateLimit.lean)对每个正深度都成立。

哪些深度恰好需要多用一位，仍缺少一般判据。若要求每条边恰好只改变一位，则是另一个嵌入问题。

## 证明思路

从一棵已经编码的树中取出以某个孩子为根的子树。第一步新增的某一位在整棵子树中都等于 1，删去它仍能保留所有标签之间的区别。这样就能把较深的构造用于较浅的树，并把许多相邻深度归到同一个证明中。

其余深度分段处理。有限范围使用显式构造、匹配与取整，深度从 12,700 起使用统一估计。各段在 Lean 中合并为对全部自然数深度的结论。

| 数学问题 | 证明入口 |
| --- | --- |
| 位串与集合的表述为何等价 | [原题定义](TreeAudit/Original.lean) · [独立位串模型](supplement/ListModel.lean) · [等价性](supplement/ListBridge.lean) |
| 哪些深度可以从较深的树推出 | [子树限制](TreeAudit/Subtree.lean) · [覆盖检查](TreeAudit/Coverage.lean) |
| 有限证书与无限范围如何衔接 | [最后 13 个深度](TreeAudit/LastThirteen.lean) · [大深度估计](TreeAudit/LargeDepth.lean) · [合并证明](TreeAudit/AllDepths.lean) |
| 最优常数与极限如何得到 | [Paper.lean](Paper.lean) 中的 `optimal_constant`、`asymptotic_constant` 与 `remainder` |

## 复现与引用

在仓库根目录使用 Python 3.9 或更高版本运行以下命令，依次核对源码与编译记录、题面实例、整数证书和错误输入测试。

```sh
python3 -B tools/verify.py
python3 -B tools/check_statement.py
python3 -B tools/integer/audit.py
python3 -B tools/integer/negative.py
```

上述脚本不运行 Lean。完整重编涵盖 1,351 个主项目文件、12 个补充文件和 `Paper.lean`。工具链、[编译步骤](verification/README.md)和[论文入口的公理输出](verification/paper.log)均随仓库提供。

本文为预印本，尚未经独立同行评审。GPT 参与了推导、写作与形式化。原创代码采用 PolyForm Noncommercial 1.0.0，论文和原创文档采用 CC BY-NC 4.0。

[引用信息](CITATION.cff)　·　[BibTeX](paper/citation.bib)　·　[署名与来源](NOTICE.md)　·　[许可](LICENSE)　·　[勘误与问题反馈](CONTRIBUTING.md)
