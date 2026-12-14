# A sharp one-coordinate bound for monotone embeddings of complete binary trees in the Boolean lattice

**GPT, 甄喜亮, 胡涵** · Preprint · 13 December 2026 · [中文](README.md)

[Paper in Chinese](paper/proof-zh.pdf) · [LaTeX](paper/proof-zh.tex) · [Lean theorems](Paper.lean) · [Proof map](paper/Lean.md) · [Verification](verification/README.md)

**Commercial use requires prior authorization.** [Request a commercial license](COMMERCIAL.md) · [Noncommercial terms](LICENSE)

Give every vertex of a complete binary tree a distinct binary string of the same length. Each step from parent to child must preserve all existing ones and turn at least one zero into a one. **How many bits does a tree of depth $d$ need?**

In 2014, domotorp asked on [MathOverflow 168099](https://mathoverflow.net/questions/168099/monotone-embedding-of-complete-binary-tree-in-hypercube) whether one extra bit beyond the lower bound obtained by counting leaf labels always suffices for the entire tree.

The paper proves that **one extra bit always suffices and is sometimes necessary**. It also determines the limiting ratio of the minimum length to the depth, predicted in the original question to be about 1.29. The limit lies between 1.29381 and 1.29382.

## Why a single bit matters

A path from root to leaf has $d$ steps. Every leaf label must therefore contain at least $d$ ones. Counting such strings gives a lower bound that ignores the $2^d-1$ internal vertices and all the constraints on which bits each branch inherits.

The theorem bounds the total cost of those constraints by a single bit. At any depth, evaluating a binomial sum narrows the minimum to two consecutive integers.

| Depth | Leaves | Leaf-counting bound | Minimum for the tree |
| ---: | ---: | ---: | ---: |
| 2 | 4 | 3 | 3 |
| 14 | 16,384 | 19 | 20 |

### Three bits suffice at depth two

```text
          000
        /     \
      100     010
     /   \   /   \
   101  110 011  111
```

All seven labels are distinct. The rightmost edge, from `010` to `111`, changes two bits at once, as the original problem allows. [Formal construction](TreeAudit/Small.lean)

### Why 19 bits fail at depth 14

There are 16,664 strings of length 19 with at least 14 ones. That gives 280 more candidates than there are leaves. The obstruction comes from the first two edges.

On each edge out of the root, choose one bit that changes to one. Every leaf belongs to one of these branches, so at least one of the chosen positions must be one. Even if the two positions differ, 834 candidate strings have zeros in both. At most **15,830** labels remain for **16,384** leaves.

The original question already noted the obstruction. The uniform upper bound proves that 20 bits suffice, so the additive constant is sharp. [Counting argument](TreeAudit/RootBound.lean) · [All-depth bound](TreeAudit/AllDepths.lean)

## Theorems and scope

Identify a string with the set of positions occupied by ones. Let $D(d)$ be the smallest $n$ for which the tree admits an injection into the subsets of an $n$-element set, with every child label strictly containing its parent label. Vertices at different depths must have distinct labels. Incomparable vertices may have comparable labels.

The minimum length allowed by leaf counting is

```math
N(d)=\min\left\{n\in\mathbb{N}:\sum_{i=d}^{n}\binom{n}{i}\ge 2^d\right\}.
```

**Theorem 1.** For every integer $d\ge 0$,

```math
N(d)\le D(d)\le N(d)+1.
```

**Theorem 2.** Let $\alpha$ be the unique solution in $(1,2)$ of

```math
\alpha\log\alpha-(\alpha-1)\log(\alpha-1)=\log 2.
```

Then $D(d)=\alpha d+O(\log d)$. In particular, $D(d)/d$ tends to $\alpha$. An [explicit error bound](supplement/RateLimit.lean) holds at every positive depth.

A general criterion for deciding which depths require the extra bit remains open here. Requiring each edge to change exactly one bit gives a different embedding problem.

## Proof outline

Restrict an embedding to the subtree rooted at a child of the root. A bit gained on the first edge is one throughout this subtree. Deleting that bit preserves distinctness and strict containment. This lets a construction at one depth supply bounds at several smaller depths.

The finite ranges use explicit constructions, matching and rounding. A uniform argument covers all depths from 12,700 onwards. The Lean proof combines these ranges into a single theorem.

| Question | Proof |
| --- | --- |
| How do binary strings correspond to sets? | [Original statement](TreeAudit/Original.lean) · [Independent list model](supplement/ListModel.lean) · [Equivalence](supplement/ListBridge.lean) |
| Which depths follow from deeper ones? | [Subtree restriction](TreeAudit/Subtree.lean) · [Coverage](TreeAudit/Coverage.lean) |
| How do the finite and infinite ranges fit together? | [Thirteen cases](TreeAudit/LastThirteen.lean) · [Large depths](TreeAudit/LargeDepth.lean) · [Combined proof](TreeAudit/AllDepths.lean) |
| Where are sharpness and the limiting ratio proved? | [Paper.lean](Paper.lean) collects `optimal_constant`, `asymptotic_constant` and `remainder`. |

## Verification and citation

Run the following commands from the repository root with Python 3.9 or later. They check the sources and build records, examples, integer certificates and rejection of altered inputs.

```sh
python3 -B tools/verify.py
python3 -B tools/check_statement.py
python3 -B tools/integer/audit.py
python3 -B tools/integer/negative.py
```

The scripts above do not invoke Lean. A full rebuild covers 1,351 core files, 12 supplements and `Paper.lean`. See the [toolchain and build instructions](verification/README.md) and the [axiom report](verification/paper.log).

This preprint has not undergone independent peer review. GPT assisted with the mathematics, writing and formalization. The original code uses PolyForm Noncommercial 1.0.0, and the paper and original documentation use CC BY-NC 4.0.

[Citation](CITATION.cff) · [BibTeX](paper/citation.bib) · [Credits and sources](NOTICE.md) · [Licenses](LICENSE) · [Corrections](CONTRIBUTING.md)
