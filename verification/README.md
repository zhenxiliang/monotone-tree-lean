# 复现与核验记录

[首页](../README.md)　·　[逐节对照](../paper/Lean.md)　·　[定理入口](../Paper.lean)　·　[英文操作说明](../README.en.md#verification)

## 2026 年 12 月 14 日复核

本次重新核对 1,351 份主项目源码、逐文件编译记录与原构建的对象摘要，并重跑[独立整数检查和四组改错测试](review-checks.log)。随后在已有主项目和补充模块上，使用回补 [Lean #8060](https://github.com/leanprover/lean4/commit/57915af218086affceebcb9135811df05e5af083) 的 4.19.0 检查器重新编译论文入口。10 项命题的公理输出与 [paper.log](paper.log) 逐字节相同。此次仅重编入口和所缺第三方依赖。全项目重编的数据来自 12 月 13 日的原始记录。

建议复核者使用含上述修复的检查器另做全量重编。下文中的版本锁对应原发行版，仅检查版本号无法确认补丁状态。可在根目录运行 `shasum -a 256 -c SHA256SUMS` 比对复核快照。

## 1　源码与历史记录

以下命令都在仓库根目录执行。需要 Python 3.9 或以上版本及标准库。保留 Python 的断言检查，不使用 `-O`。

```sh
python3 tools/verify.py
python3 tools/check_statement.py
python3 tools/integer/audit.py
python3 tools/integer/negative.py
```

| 命令 | 核对的内容 |
| --- | --- |
| [verify.py](../tools/verify.py) | [SHA-256 清单](SOURCES.sha256)、导入顺序、主项目逐文件编译记录、编译器输出摘要、补充记录和选定结论的公理列表 |
| [check_statement.py](../tools/check_statement.py) | 独立计算计数门槛和跳点，对照附录 A 两张表和 Lean 清单，核对深度 14 的障碍，验证深度 2、7、14 的全树标签 |
| [audit.py](../tools/integer/audit.py) 和 [finite.py](../tools/integer/finite.py) | 检查主项目导入图，重算门槛，遍历两张表的 131,071 和 1,048,575 个顶点，复算 68 份固定深度与 62 份批量证书中的整数检查 |
| [negative.py](../tools/integer/negative.py) | 在内存副本中修改跳点、表块编号、深度 60 的常量和一份批量参数，四种改动均应被拒绝 |

这些命令离线运行，不调用 Lean。它们用于发现不一致和复算具体数值。跟随源码分发的散列值能检查文件一致性，不能独立认证作者或来源。仓库的 [GitHub Actions 工作流](../.github/workflows/checks.yml) 仅运行上述四项检查。

## 2　重新运行 Lean

安装 Git 和 [elan](https://github.com/leanprover/elan)。请保留 [lean-toolchain](../lean-toolchain) 和 [lake-manifest.json](../lake-manifest.json)。固定工具链为 Lean 4.19.0，[Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) 与其他依赖均固定到提交。首次获取依赖需联网。

```sh
lake exe cache get
lake env python3 tools/verify.py --smoke
```

快速测试从空目录编译 [Tree](../TreeAudit/Tree.lean)、[Original](../TreeAudit/Original.lean) 和 [补充清单](supplement.txt) 的前九项。它可发现工具链、依赖和命题转换模块的环境问题，不包含全称结论。

**完整重编**使用下面这条命令。快速测试为可选步骤。

```sh
lake env python3 tools/verify.py --full
```

脚本检查 Lean 版本和 9 个依赖的提交，创建新的临时目录，将 `LEAN_PATH` 限定到新产物目录和第三方库路径。它逐一复制并编译 [1,351 个主项目文件](modules.txt)、[12 个补充模块](supplement.txt) 和 [Paper.lean](../Paper.lean)。源文件都从当前工作树读取。每次运行都会从空的项目产物目录开始，可以复用已下载的第三方库。

完整模式按顺序运行，建议预留数小时。每个文件成功后会输出 `PASS`，最后一个应是 `PASS Paper.lean`。出现编译失败或论文入口的公理列表不符时，脚本以非零状态退出。临时产物在退出时清理。源代码摘要与本次发布绑定，如要改写证明并迭代，请使用普通构建。

```sh
lake build
lake env lean -s65536 Paper.lean
```

[Lake 配置](../lakefile.toml) 注册了主项目、验收文件、补充库和论文入口。普通构建可复用本地已有结果。单独执行最后一条命令前须先构建依赖，以便找到 `FinalComparison` 等模块。

## 3　怎样解读随附的证据

| 范围 | 原始记录 | 结果与边界 |
| --- | --- | --- |
| 主项目 | [构建摘要](build.json)、[逐文件记录](compiled.csv)、[交叉核对](crosscheck.log) | 2026-12-13 独立重编，1,351 个文件全部成功，0 次失败。6 个文件共 77 条未使用变量警告，原文在 [diagnostics](diagnostics/) |
| 主定理与验收 | [主入口输出](root.log)、[独立类型检查](acceptance.log)、[公理列表](axioms.json) | [TreeAudit.lean](../TreeAudit.lean) 核验命名空间内 19,008 个定理声明。[Acceptance.lean](../Acceptance.lean) 直接检查展开后的命题 |
| 补充形式化 | [补充日志](supplement.log) | 12 份补充源码均有成功记录。[TraceAudit](../supplement/TraceAudit.lean) 扩大检查范围到含私有辅助声明的 19,227 个定理，并追踪主证明对证书的依赖 |
| 本版论文入口 | [Paper.lean 输出](paper.log) | 整理时使用上述主项目独立重编的产物，重新编译 12 份补充源码和新增入口，10 项结果均通过 |
| 独立算术交叉检查 | [原题与实例](statement-tests.log)、[整数复算](integer-checks.log)、[错误输入](negative-tests.log) | 仓库内脚本已适配当前目录结构。原始记录来自对归档的检查，输出措辞和现有脚本略有差异 |

主定理和论文入口十项结论的传递公理集合为 `propext`、`Classical.choice`、`Quot.sound`。检查依赖 Lean 内核、标准库和所列第三方库。Lean 检查的是已形式化的命题，不能自动判定自然语言题意、论文中每一句话或研究优先权。

**两个容易混淆的计数**　[build.json](build.json) 的 `supplement.passed = 13` 指原独立构建为第三方依赖补编的 13 个 Mathlib 模块。本仓库 [supplement](../supplement/) 中的 12 个文件用于命题等价、渐近结果与审计，另有单独的编译记录。

**版本来源**　主项目取自 `monotone-tree-lean-complete.zip`，原包 SHA-256 为 `e3fcc83ff6ebd38986941670b54dc4e4e8eab9a9a528a81ab5d294a88b48107f`。补充源码和独立复核记录取自 `monotone-tree-clean-review.zip`，原包 SHA-256 为 `ed56c4616572ef136404ad6deef03f7c8031322a663fe1e0b669e78eb03e5ad4`。原包的摘要只用于追溯。读者可直接在本仓库复验，无需下载历史归档。

本版保留原 1,363 个 Lean 文件的字节内容，新增 `Paper.lean`，扩展 Lake 目标并补入依赖锁。历史记录里的归档摘要、计时和编译器产物摘要对应当时的构建。运行机器、路径和调度方式会影响耗时及产物字节。

## 4　重新排版论文

[中文手稿](../paper/proof-zh.tex) 是单个自含的 TeX 文件，文献表已嵌入。需要 xeCJK、newtxmath、titlesec、booktabs、needspace、fancyhdr 等宏包。使用 Tectonic 可自动处理交叉引用，也可使用 XeLaTeX 编译至交叉引用稳定。

```sh
cd paper
tectonic proof-zh.tex
```

```sh
# 在 paper 目录中使用 XeLaTeX 的等价操作
xelatex -halt-on-error proof-zh.tex
xelatex -halt-on-error proof-zh.tex
```

随附 [PDF](../paper/proof-zh.pdf) 使用 Tectonic 排版，共 28 页。采用 A4 单栏版式，中文正文为五号宋体，标题为黑体，英文为 Times New Roman，公式使用 NewTX Math。系统字体不可用时，中文使用 Fandol，英文使用 TeX Gyre Termes。排版环境不同可能改变分页。正文以章节、公式编号和模块名定位证明。
