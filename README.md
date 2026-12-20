# Ranks of Prime Quadratic Twists in Prescribed Frobenius Classes

> **状态声明 / Status:** 本仓库为 AI 协作研究预印本及配套 Lean 4.24.0 形式化开发，**尚未经过同行评审**。主定理为**条件性定理**：假设椭圆曲线 $`L`$-函数（及定理 2 的二次对称幂 $`L`$-函数）的 Riemann 猜想与 Dedekind $`\zeta`$-函数广义 Riemann 猜想的光滑 Chebotarev 推论；代数秩尾推论另需弱 BSD，而定理 2 的代数秩 1 与有限 Tate–Shafarevich 群结论由经典 Gross–Zagier–Kolyvagin 定理直接给出，无需弱 BSD。
>
> *AI-collaborative research preprint and companion Lean 4.24.0 formalization (**not peer reviewed**). All main results are **conditional** on Elliptic RH (`P3(1)`), the smooth Chebotarev prime estimate from Extended RH (`R`), and for Theorem 2 Symmetric-Square RH (`P3(2)`). The algebraic rank-tail corollary additionally assumes weak BSD (`P1`), whereas Theorem 2's simultaneous algebraic rank-one and finite Tate–Shafarevich group conclusion follows via classical Gross–Zagier–Kolyvagin without `P1`.*

---

## 论文与源码 / Paper & Artifacts

* **论文 PDF（18 页 A4，Tectonic 零警告复现）**：[paper/main.pdf](paper/main.pdf)
* **论文 LaTeX 源码与编译说明**：[paper/main.tex](paper/main.tex) · [paper/README.md](paper/README.md)
* **Lean 4.24.0 形式化总览与核验入口**：[lean/README.md](lean/README.md) · [lean/Conventions.lean](lean/Conventions.lean) · [lean/verify.ps1](lean/verify.ps1) · [lean/verify.log](lean/verify.log)
* **第三方许可说明**：[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)

---

## 核心结果 / Main Results

对有理数域上的椭圆曲线 $`E/\mathbb{Q}`$（导子 $`N = N_E`$、根数 $`w(E)`$）、有限 Galois 扩张 $`L/\mathbb{Q}`$（次数 $`n_L = [L:\mathbb{Q}]`$、绝对判别式 $`D_L = |\operatorname{disc} L|`$）及**预先选定的任意共轭类** $`C \subseteq \operatorname{Gal}(L/\mathbb{Q})`$，固定 $`\kappa, \lambda \ge 0`$、$`B \ge 2`$、$`1/2 + \lambda < \theta \le 1`$ 与增长常数 $`K_1, K_2 \ge 1`$，记 $`T = \log X`$、$`d = 2 + \kappa`$、$`\sigma = \theta - 1/2 - \lambda \in (0, 1/2]`$、$`\alpha_* = \sigma / d`$。允许 $`E, L, C`$ 随 $`X \ge 3`$ 同时变化并满足

```math
N \le K_1 X^\kappa, \qquad \log(2 D_L) + n_L T \le K_2 X^\lambda T^B, \qquad X^\theta \le H \le X.
```

对样本 $`\mathcal{S}_C = \{X < p \le X + H : p \nmid 2 N D_L,\ \operatorname{Frob}_p(L/\mathbb{Q}) \in C\}`$ 中的素数（可选附加与 $`L(\sqrt{-N})`$ 相容的根数条件 $`w(E_p) = w \in \{\pm 1\}`$），考察素数二次扭转 $`E_p = E^{p^*}`$（$`p^* = (-1)^{(p-1)/2} p`$），记 $`r_p = \operatorname{ord}_{s=1} L(E_p, s)`$ 与 $`a_p^{\mathrm{alg}} = \operatorname{rank} E_p(\mathbb{Q})`$，并赋予 $`\mathcal{S}_C`$ 中每个素数等概率 $`\mathbb{P}_C, \mathbb{E}_C`$。

* **Theorem 1（高秩超指数尾界与临界指数矩 / Super-exponential rank tails & critical exponential moments）**：假设 `R` 与 `P3(1)`，对所有充分大的 $`X`$ 样本非空，且存在仅依赖固定参数和增长常数的 $`K_0 > 0`$，使得对任意实数 $`R \ge 2`$（无论是否附加相容根数条件）一致成立

```math
\mathbb{P}_C(r_p \ge R) \le \exp\!\bigl(K_0 R - \alpha_* R(\log R + \log\log R)\bigr).
```

  特别地，对任意 $`\varepsilon > 0`$ 与整数 $`R \ge 2`$ 有 $`\mathbb{P}_C(r_p \ge R) \ll_\varepsilon \exp(-(\alpha_* - \varepsilon) R \log R)`$，且对任意固定的 $`0 \le \gamma < \alpha_*`$ 与 $`A \in \mathbb{R}`$（以及 $`\gamma = \alpha_*`$ 时的某个固定 $`A < 0`$），临界加权指数矩一致有界：

```math
\mathbb{E}_C \exp\!\bigl(\alpha_* r_p \log(2 + r_p) + \gamma r_p \log\log(3 + r_p) + A r_p\bigr) \ll_{\gamma, A} 1.
```

  附加 `P1`（弱 BSD）后，上述四项估计均同时对代数秩 $`a_p^{\mathrm{alg}}`$ 成立（Corollary 1）。

* **Theorem 2（奇根数相容类中的秩 1 正比例 / Positive rank-one proportion in odd compatible classes）**：假设 `R`、$`\mathrm{P3(1)}`$ 与 `P3(2)`（含 CM 曲线的二次对称幂 RH）。对任意相容地强制根数 $`w(E_p) = -1`$ 的共轭类，若 $`\theta > 9/10 + \lambda + \kappa/5`$，则对充分大的 $`X`$ 一致有

```math
\mathbb{P}_C(r_p = 1) \ge \frac{5}{4} - \frac{d}{4\sigma} - O\!\left(\sqrt{\frac{1 + \log T}{T}}\right).
```

  当 $`\kappa = \lambda = 0`$ 时余项收紧为 $`O((1 + \log T)/T)`$；特别地，对固定曲线 $`E/\mathbb{Q}`$、固定 Galois 扩张 $`L/\mathbb{Q}`$ 与二进区间 $`H = X`$（$`\kappa = \lambda = 0,\ \theta = 1`$），尾指数与秩 1 比例主项均为 $`1/4`$（$`\mathbb{P}_C(r_p = 1) \ge 1/4 - O((1 + \log T)/T)`$）。由经典 Gross–Zagier–Kolyvagin 定理，同样的下界对同时满足 $`r_p = a_p^{\mathrm{alg}} = 1`$ 且 $`\#\mathrm{Sha}(E_p/\mathbb{Q}) < \infty`$ 的素数比例成立，**无需 `P1`**。本工作不对偶根数情形声称秩 0 正比例。

* **Corollary 2（剩余类与共轭类并 / Residue classes & unions）**：取 $`L = \mathbb{Q}(\zeta_Q)`$ 覆盖模 $`Q \ll X^\lambda`$ 的任意相容既约剩余类，并推广到预算范围内任意非空共轭类并（附加根数时要求至少含一个相容类）。

* **关键方法（Key techniques）**：
  1. **单一主元删减解纠缠（Single pivot deletion over $`\mathbb{F}_2`$）**：通过 Kummer 理论证明 $`\dim_{\mathbb{F}_2} W \le \log_2 n_L`$，删去至多 $`\log_2 n_L`$ 个主元素数坐标即可彻底消除扩张 $`L`$ 强制的所有二次关系，且删减与坏素数总代价仅为 $`O(\sqrt{T \log(2T)})`$，每个剩余非平方乘积只需单独进入一个二次扩张 $`L(\sqrt{m})`$。
  2. **分段变阶矩到达临界指数（Piecewise-varying moment orders）**：按对数尺度 $`j = \lfloor s(1 - \log\ell/u) \rfloor`$ 将保留素数和切分，利用三角核靠近上端点消失在方差中额外收回三层 $`\log R`$，并在低频段递增矩阶 $`k_j = \lfloor \alpha_* R (1 + (j-4)/s) \rfloor`$，精确抵消线性项并获得 $`-\alpha_* R(\log R + \log\log R)`$ 衰减。
  3. **固定支撑正定单层三角核极值性（Turán reflection optimality）**：通过两排等距点正定二次型给出 $`g(x) + g(1-x) \le 1`$ 与 $`\int g \le 1`$，证明在固定支撑正定单层方法中三角核对导子主项已达最优。

---

## Lean 4.24.0 独立复现与校验摘要 / Lean 4.24.0 Verification

* **工具链**：Lean `4.24.0` + Mathlib `v4.24.0`，全部模块在干净空目录中以 `--trust=0 -DwarningAsError=true` 从源码编译。
* **规模与覆盖**：**115** 个 Lean 源文件（**8,264** 行；**113** 个证明模块、**163** 个显式定义/结构、**496** 份具名证明依赖清单、**1,164** 条独立声明与 **832** 条定理条目内核重放），**0** 个 `sorry` / `admit` / 自定义 `axiom` / `native_decide` / `unsafe` / 警告。
* **全局基础公理**：全部 1,164 条重放声明合集仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
* **算术边界说明**：Lean 形式化验证显式算术输入（`CorollaryR`、`Composita`、`Local`、`Explicit`、`Symmetric`、`RootLaw`、`GZK`、`WeakBSD`）到全部主定理与推论的完整归约，包括平滑到尖截断转换、$`\mathbb{F}_2`$ 平方类主元删除、二次互反律、偶阶矩配对、分段变阶临界尾界、对称平方分部求和、定量秩 1 下界及 Turán 反射不等式；椭圆曲线/Frobenius 解释与上游 2026 年 12 月预印本假设保持在显式边界内（见论文第 11 节与 [lean/README.md](lean/README.md)）。

独立复现命令（在 `lean/` 目录下，将 `LEAN_PATH` 或 `-MathlibPath` 指向已编译的 Mathlib `v4.24.0` 及其依赖库目录）：

```powershell
# PowerShell 7
pwsh -NoProfile -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Threads 6

# Windows PowerShell 5.1
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Threads 6
```

校验脚本自动检查全部 **120** 个文件的相对 SHA-256 清单、在临时目录以 `--trust=0 -DwarningAsError=true` 编译全部 113 个证明模块、运行 [Check.lean](lean/Check.lean) 与 [Kernel.lean](lean/Kernel.lean) 零信任重放，并逐字节比对 [verify.log](lean/verify.log)。

---

## 协作说明 / Credits

本仓库的 18 页 A4 论文与 115 个 Lean 4.24.0 源文件（8,264 行，496 条核验证明，1,164 条内核重放声明）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。

*Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: an 18-page A4 preprint and 115 Lean 4.24.0 source files (8,264 lines, 496 audited proofs, 1,164 kernel-replayed declarations).*

---

## License

MIT License. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
