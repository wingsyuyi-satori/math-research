# 双抛物生成群中的关系

[有理数情形](Statement.lean#L18-L40) · [迹判据](Statement.lean#L42-L48) · [多项式约束](Statement.lean#L81-L102) · [算术性归约](Statement.lean#L252-L260) · [26 个定理逐项索引](verification/THEOREMS.md)

署名 **wingsyuyi-satori**。OpenAI Codex 深度参与推导、形式化、测试和写作。这组预印本尚未经过同行评议。整仓原创材料采用 [Apache-2.0](../LICENSE)。

[第四篇修订稿](../rational-arithmeticity/paper/04-arithmeticity.pdf)与[独立 Lean 工程](../rational-arithmeticity/lean/)补上了一般有理参数的分数平移，给出精确同余群、指数和含非平凡幺幂元的有理稠密子群分类。下文保留合订本的范围与核验方式。

## 先读哪一份

- [8 页中文导读](output/pdf/lu-extensions-zh.pdf)给出问题、矩阵约定和复核入口。[132 页英文合订本](output/pdf/lu-extensions.pdf)按证明的依赖顺序编排。
- [第一篇](output/pdf/01-freeness.pdf)讨论带幺幂元的有理矩阵群。[第二篇](output/pdf/02-uniform-relations.pdf)讨论任意结合含幺环内的统一关系和长度。
- [第三篇](output/pdf/03-short-relations.pdf)研究连续行列式（continuant）、最短关系及参数空间，比合订本多出一节 Riley 边界上的强制子词。新增几何证明使用 Bowditch 2023 年修订的预印本，尚未形式化。
- [第四篇](output/pdf/04-arithmeticity.pdf)研究矩阵成员资格、算术群和代数参数。[Smilga 专题摘编](output/pdf/smilga-arithmeticity.pdf)可单独阅读。各篇覆盖范围见[论文索引](PAPERS.md)。

## 原猜想在何处出现

令 $X,Y\in\mathrm{SL}_2(\mathbb Q)$，$\mathrm{tr}(Y)=2$，取 $T=\mathrm{tr}(X)$ 和 $d=\mathrm{tr}(XY)-T$。这对指定生成元自由生成的充要条件为

$$d\ne0\quad\text{且}\quad |T+nd|\ge2\quad(n\in\mathbb Z).$$

当 $d\ne0$ 时，只需检查 $-T/d$ 两侧的相邻整数。取 $X=L(q)$ 为左下角为 $q$ 的下剪切，$Y=U(1)$ 为右上角为一的上剪切，此时 $T=2,d=q$。对每个有理数 $0<|q|<4$，相应子群非自由。$q=0$ 时指定生成映射有核，像群为无限循环群。两种表述在这里要分开。

## 已证明的归约及待解问题

写 $q=s/t$ 为既约非整数有理数，$t>1$，记 $\Gamma_q=\langle L(q),U(1)\rangle$。任何非整数上平移都能推出 $U(1/t)\in\Gamma_q$，并进而给出两族局部化初等矩阵。合订本对此给出了书面证明，修订稿还给出了[对应的形式化步骤](../rational-arithmeticity/lean/PROOF.md)。

[全称归约](Statement.lean#L252-L260)证明了下列两个命题等价。

1. 对每个 $0<|s/t|<4$ 的上述输入都有 $U(1/t)\in\Gamma_q$。
2. 对每个 $2<s/t<4$ 的上述输入，令 $p$ 为 $t$ 的最小素因子，都有 $U(1/p)L(q)U(-1/p)\in\Gamma_q$。

合订本证明了两者等价。修订稿的[一般平移定理](../rational-arithmeticity/lean/review/IVSection.lean#L21-L41)证明了第一条，因而两条全称命题都成立。
分母至 22 的 599 个正输入有 Lean 证书，其中 596 个非整数输入都得到指定平移。分母从 2 至 100 的 12,172 个非整数正输入另由 Python 精确复核。

## 从干净目录复核

进入本目录，准备 Elan、Git 和 Python 3.10 或更新版本。Lean 与 mathlib 均锁定为 v4.35.0。逐行执行以下命令。

```sh
lake exe cache get
lake build
lake env python verify.py --kernels
lake env python scripts/check_statements.py
python scripts/check_examples.py
```

[Statement.lean](Statement.lean) 仅导入 mathlib。[Audit.lean](Audit.lean) 汇集四组正式证明。审计覆盖 220 个声明，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。四个独立的 `Challenge.lean` 供 Comparator 出题，含 26 个逐条登记的 `by sorry`。证明模块均不导入它们。完整命令和回放记录见[复现指南](VERIFICATION.md)。

[Palomar 预检](Palomar/README.md)负责机械比较。定理是否准确表达原问题、引文及书面论证是否充分，仍需数学审阅。
