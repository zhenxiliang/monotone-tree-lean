# A Sharp One-Coordinate Bound for Monotone Embeddings of Complete Binary Trees in the Boolean Lattice

**GPT · 甄喜亮 · 胡涵**　|　Preprint, 13 December 2026　|　[中文](README.md)

[Paper in Chinese with English abstract](paper/proof-zh.pdf) · [LaTeX](paper/proof-zh.tex) · [Lean statements](Paper.lean) · [Proof map in Chinese](paper/Lean.md) · [Verification records](verification/README.md)

> Internal review copy. The bound leaves two candidate values at each depth. It does not identify the exact minimum at every depth. See the [review process](CONTRIBUTING.md) and [verification notes](verification/README.md).

## Which conjecture does this prove?

We prove the conjecture in [domotorp’s MathOverflow question 168099](https://mathoverflow.net/questions/168099/monotone-embedding-of-complete-binary-tree-in-hypercube) that **one coordinate beyond the leaf-counting lower bound always suffices** for a monotone embedding of the entire complete binary tree. The question was posted in 2014 and revised in January 2015. We also make its prediction of roughly 1.29 coordinates per level precise by determining the limiting ratio.

## Why one coordinate matters

Counting labels for the $2^d$ leaves ignores all $2^d-1$ internal vertices and every containment constraint along an edge. Enforcing all these conditions costs at most one extra coordinate, independently of the depth.

| Depth | Leaf-counting minimum | Actual minimum |
| --- | ---: | ---: |
| 2 | 3 | 3 |
| 14 | 19 | 20 |

At depth 2, label the root `000` and its children `100` and `010`. Use `101` and `110` under the first child and `011` and `111` under the second. All seven labels are distinct and every edge preserves each existing one and adds at least one more.

At depth 14, there are 16,664 strings of length 19 with at least 14 ones, more than the 16,384 leaves. Yet each of the two branches must retain a bit gained at its first step. This leaves at most 15,830 possible leaf labels. The original question already noted that 19 coordinates fail. The theorem rules out a gap of two or more at *any* depth. See the [formal examples](TreeAudit/Small.lean).

## Model

Let $T_d$ consist of all binary strings of length at most $d$, including the empty string. Write $D(d)$ for the least $n$ admitting an injection $f:T_d\to 2^{[n]}$ such that $f(x)\subsetneq f(xb)$ whenever $|x|<d$ and $b\in\{0,1\}$. An edge can add several elements. Labels of incomparable vertices may be comparable. All vertices, including those on different levels, must have distinct labels.

The $2^d$ leaves need labels of size at least $d$. Define

$$
N(d)=\min\left\{n\in\mathbb N:\ \sum_{i=d}^n\binom ni\ge 2^d\right\}.
$$

## Results

**Theorem 1.** For every integer $d\ge 0$,

$$
\boxed{N(d)\le D(d)\le N(d)+1.}
$$

The example at depth 14 makes the additive constant optimal. The theorem leaves open the classification of depths requiring the extra coordinate. It does not address the stricter problem in which each edge must change exactly one bit.

**Theorem 2.** There is a unique $\alpha\in(1,2)$ satisfying $\alpha\log\alpha-(\alpha-1)\log(\alpha-1)=\log 2$. We have $1.29381<\alpha<1.29382$ and $D(d)=\alpha d+O(\log d)$. An [explicit error bound](supplement/RateLimit.lean) holds at every positive depth.

The proof combines subtree restriction, finite extension tables, fractional matching, dependent rounding and a potential argument. It treats the remaining infinite range by uniform estimates. The finite certificates are checked within Lean.

## Reading the formalization

- [Paper.lean](Paper.lean) presents ten results in manuscript order, including a separate check of [thirteen finite cases](TreeAudit/LastThirteen.lean).
- [Tree.lean](TreeAudit/Tree.lean) defines the two minima. [Original.lean](TreeAudit/Original.lean) and [AllDepths.lean](TreeAudit/AllDepths.lean) relate the set formulation to a single injection into binary words and prove the sharp bound.
- [ListModel.lean](supplement/ListModel.lean) encodes the question independently using lists of bits. [ListBridge.lean](supplement/ListBridge.lean) proves equivalence. [FinalComparison.lean](supplement/FinalComparison.lean) applies the result to the list and set formulations and derives the limit.
- [Root output](verification/root.log), [supplementary checks](verification/supplement.log) and [paper output](verification/paper.log) record the axiom checks. The three dependencies of the ten displayed results are `propext`, `Classical.choice` and `Quot.sound`.

## Verification

From the repository root with Python 3.9 or later, run the following offline checks. These do not invoke Lean.

```sh
python3 tools/verify.py
python3 tools/check_statement.py
python3 tools/integer/audit.py
python3 tools/integer/negative.py
```

For an actual Lean build, install Git and [elan](https://github.com/leanprover/elan). Use the committed toolchain and manifest. Fetch dependencies once, then choose a quick environment test or the full reconstruction.

```sh
lake exe cache get
lake env python3 tools/verify.py --smoke
lake env python3 tools/verify.py --full
```

The smoke test only compiles eleven modules. The full command rebuilds 1,351 core files, 12 supplements and `Paper.lean` sequentially in a new temporary directory, using only the pinned third-party libraries and the fresh project objects. Allow several hours. For ordinary incremental work use `lake build`. The automated GitHub workflow runs the offline checks only.

## Citation and terms

The preprint and the accompanying Lean sources are dated 13 December 2026. The core package version is `0.7.1`. Cite the [preprint](paper/citation.bib) and record the commit used for verification. [CITATION.cff](CITATION.cff) provides machine-readable metadata. GPT is the AI system credited for assisting with research, writing, formalization and automated review. The preprint has not undergone independent human peer review. No priority claim is made here.

The original software is available under [PolyForm Noncommercial 1.0.0](LICENSES/PolyForm-Noncommercial-1.0.0.txt). The manuscript and documentation are under [CC BY-NC 4.0](LICENSES/CC-BY-NC-4.0.txt). See [LICENSE](LICENSE) and [NOTICE](NOTICE.md) for scope, expressly permitted organizational uses and attribution.
