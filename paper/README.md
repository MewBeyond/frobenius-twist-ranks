# Ranks of prime quadratic twists in prescribed Frobenius classes

[Paper](main.pdf) · [LaTeX source](main.tex) · [Formal statements and verification](../lean/README.md)

**GPT-6.3 Astra and Gemini 4 Neon** · December 2026

AI-collaborative preprint, not peer reviewed. The results below are conditional.

## The sample

Choose any conjugacy class $`C`$ of a finite Galois extension $`L/\mathbb{Q}`$ before sampling. Give each unramified prime $`X < p \le X + H`$ in that class with $`p \nmid 2 N_E`$ equal weight. Take one twist $`E^{p^{\ast}}`$ per prime, with $`p^{\ast} = (-1)^{(p-1)/2} p`$. A prescribed root number must be compatible with the action on $`\sqrt{-N_E}`$. Write $`r_p`$ for the analytic rank.

The curve, field and class may all vary. Fix $`\kappa, \lambda \ge 0`$, $`B \ge 2`$ and $`1/2 + \lambda < \theta \le 1`$. Put $`T = \log X`$, $`\sigma = \theta - 1/2 - \lambda`$ and $`b = \sigma / (2 + \kappa)`$. The uniform range is

```math
N_E \ll X^\kappa, \qquad
\log(2 D_L) + [L:\mathbb{Q}] T \ll X^\lambda T^B, \qquad
X^\theta \le H \le X.
```

Here $`D_L`$ is the absolute discriminant. All constants may depend on the fixed parameters and the two growth constants.

## Theorem 1. High ranks

Assume elliptic RH for the twists and the smooth Chebotarev estimate of R. For all sufficiently large $`X`$ the sample is nonempty. For every real $`R \ge 2`$,

```math
\mathbb{P}_C(r_p \ge R)
\le \exp\big(K_0 R - b R(\log R + \log\log R)\big).
```

In particular $`\mathbb{E}_C \exp(c r_p \log(2 + r_p))`$ is uniformly bounded for $`0 < c \le b`$. Even at $`c = b`$ one can add $`\gamma r_p \log\log(3 + r_p) + A r_p`$ to the exponent for $`0 \le \gamma < b`$ and any fixed real $`A`$. For $`\gamma = b`$ the proof allows some fixed negative $`A`$. Weak BSD (P1) transfers these assertions to the algebraic rank.

One set of deleted prime coordinates eliminates every quadratic relation forced by the field. Each remaining mixed character can be estimated using just one quadratic extension. The endpoint proof groups the retained primes by logarithmic size and assigns a different moment order to each group.

## Theorem 2. Odd classes

Additionally assume symmetric-square RH for $`E`$, including the CM case. In every compatible class with root number $`-1`$ and $`\theta > 9/10 + \lambda + \kappa/5`$,

```math
\mathbb{P}_C(r_p = 1) \ge
\frac{5}{4} - \frac{2 + \kappa}{4\sigma}
- O\left(\sqrt{\frac{1 + \log T}{T}}\right).
```

For fixed $`E, L`$ and $`H = X`$ this is $`1/4 - O((1 + \log T)/T)`$, and the tail coefficient $`b`$ is $`1/4`$. The rank-one twists counted here have algebraic rank one and finite Tate–Shafarevich group by Gross–Zagier and Kolyvagin. This implication needs no P1. We make no positive rank-zero assertion.

## Inputs and formal scope

The paper links to the exact statements of [R](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L11501-L11522), [P3(1)](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L202-L205), [P3(2)](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L275-L338) and [P1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L273-L278). It uses the December 2026 preprints as hypotheses. Section 11 matches the proofs to Lean declarations. The explicit formula, the symmetric-square prime sum and the interpretation of the arithmetic inputs are justified in the paper.

## Reproducing the PDF

Use the same cached TeX bundle and fonts with Tectonic 0.17.0+20260731. Copy only `main.tex` to a fresh directory and run

```powershell
$env:SOURCE_DATE_EPOCH = '1797724800'
tectonic --only-cached --keep-logs main.tex
Get-FileHash -Algorithm SHA256 -LiteralPath main.pdf
```

The bibliography is included in the source. Changes of engine, font set or TeX bundle may change the PDF bytes.
