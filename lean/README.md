# Prime quadratic twists in prescribed Frobenius classes

This is the Lean 4.24.0 development accompanying the [paper](../paper/main.pdf). It proves conditional estimates for finite samples with constants uniform over varying arithmetic data. Use Mathlib v4.24.0.

## Statements

Start with [Conventions.lean](Conventions.lean) and the namespace `Twist.Article`. The parameter record fixes $\kappa,\lambda,\theta,B$ and a common constant $K\ge1$. This constant can dominate both growth constants in the paper, the three fixed smooth-test costs and the constants in the analytic inputs in use. For $T=\log X$, write $d=2+\kappa$ and $\sigma=\theta-1/2-\lambda>0$.

| Declaration | Conclusion |
| --- | --- |
| `rank_tails` | For every $\varepsilon>0$, the analytic tail has exponent $\sigma/d-\varepsilon$ for every integer $R\ge2$. |
| `moments` | The average of $\exp(c r_p\log(2+r_p))$ is uniformly bounded for $0<c<\sigma/d$. |
| `refined_tail` | With $b=\sigma/d$, every real $R\ge 2$ has tail at most $\exp(K'R-bR(\log R+\log\log R))$. |
| `critical_moments` | At the leading coefficient $b$, one may add $\gamma r_p\log\log(3+r_p)+A r_p$ to the exponent for any $0\le\gamma<b$ and fixed real $A$. |
| `double_endpoint` | At $\gamma=b$ the same conclusion holds for some fixed negative $A$. |
| `odd_classes` | For sign $-1$, the rank-one proportion is at least $5/4-d/(4\sigma)-\varepsilon$ for all sufficiently large $X$. |
| `quantified_odd` | The error in the odd-class estimate is $O(\sqrt{(1+\log T)/T})$. |
| `dyadic_odd` | With $\kappa=\lambda=0$ and $\theta=1$, the lower bound is $1/4-O((1+\log T)/T)$. |
| `odd_joint` | Given `GZK`, the bound of `odd_classes` holds for simultaneous analytic and algebraic rank one and finite Tate–Shafarevich group. |
| `joint_identity`, `joint_rate`, `joint_dyadic` | Equality of the two rank-one samples under `GZK` transfers both quantitative error estimates exactly. |
| `algebraic_identity`, `conditional_rank_transfer` | Under `WeakBSD`, the real-threshold events and all rank averages transfer to Mordell–Weil ranks. |
| `fixed_bounds` | The tail endpoint and the odd-class lower bound are both $1/4$ at $\kappa=\lambda=0$ and $\theta=1$. |

In the uniform statements the constants and lower threshold come before the sample data. [Data](Twists/Data.lean) uses real powers of $X$ and $\log X$. The [sample identity](Twists/ArticleSample.lean) exhibits the class of an arbitrary representative in a finite group, the half-open interval, unramified primes, the exclusion of divisors of $2N$ and the optional root sign. `Article.counting` identifies probabilities with ordinary set cardinality divided by sample size. A class is specified by a group element. Nonemptiness of the prime sample for large $X$ is proved.

In the remainder of this guide names are relative to `Twist`. [Tails](Twists/Tails.lean) and [Parity](Twists/Parity.lean) also state the results with a smaller set of inputs in $T$ units. `share_positive` proves that the one-sided constant is positive precisely for $\theta>9/10+\lambda+\kappa/5$. The rank-one inequality itself holds over the whole range of parameters, with no positive conclusion when the constant is nonpositive.

## Arithmetic boundary

The proof uses finite records for local coefficients, ranks, conductors, signs and the finiteness assertion. The interpretation of these records by elliptic curves, and of the prime labels by Frobenius elements, belongs to the paper. The upstream hypotheses are ordinary arguments.

* [CorollaryR](Twists/CorollaryR.lean) receives the relative-length, density-normalized smooth estimate from R for subintervals of the window. The cost is a function of the test. Its maximum for three particular tests is bounded by $K$. `CorollaryR.specialize` constructs the smaller `Window.Chebotarev` input. The tests, their compact supports in $(0,1)$, smoothness in every order and integrals are proved in [Transition](Twists/Transition.lean) and [TestIntegrals](Twists/TestIntegrals.lean).
* [Composita](Twists/Composita.lean) receives the Galois description of a quadratic compositum for each positive $m\le X$ lacking a square root in the chosen field. It includes a finite Galois extension of $\mathbb{Q}$, Frobenius representatives in the direct product, the quadratic coordinate and discriminant divisibility. `Composita.lifts` produces `QuadraticLifts`, the interface used by `Core`. [ClassLift](Twists/ClassLift.lean) deduces the degree, class size and exact prime fibre. [SignClass](Twists/SignClass.lean) proves the two compatible sign constructions and the empty sample in the incompatible case. The link of the selected class to the original one is `Request`.
* [Curve](Twists/Curve.lean) specifies `Local` and `Explicit`. These are the local conductor and Euler rules and the P3(1) triangle inequality with the gamma term, small primes and powers of order at least three covered by $K$. The first two powers at primes at least five still include the bad primes. The formal proof handles their removal, reciprocity and the pivotal coordinates.
* The second theorem uses `Symmetric`, the P3(2) prime sum over **all** good primes with normalized coefficient $\lambda_\ell^2-1$, and `RootLaw`, the twist sign and functional-equation parity. `GZK` is the rank-one implication used for the joint conclusion. `WeakBSD` supplies the separate algebraic tail and moment corollaries `algebraic_tail` and `algebraic_moment`. The analytic tail needs none of these four inputs.

## Proof routes

* `smooth_to_sharp` and `class_counts` telescope the tests, bound the edge strips and treat every prefix. [LogIntegral](Twists/LogIntegral.lean) proves the logarithmic integral formula by integrating the finite step sum. `sample_asymptotic` proves uniform relative convergence. `signed_average` applies finite Abel summation after the two logarithmic counts cancel.
* [Kummer](Twists/Kummer.lean) constructs the sign action of the actual field automorphisms. [BinarySpace](Twists/BinarySpace.lean) identifies the dimension over the field with two elements. `field_pivots` deletes exactly that many coordinates. `select_primes` then bounds every surviving mixed character of admissible length. `deletion` and `divisorSum` control the two costs independently.
* `even_moment` compares with an independent sign cube and counts pairings by erasing a letter. The proof includes order zero. `mestre` proves the individual cutoff without a Chebotarev hypothesis. [Support](Twists/Support.lean) and [Absorb](Twists/Absorb.lean) handle the floor, product length and both terms in the growing moment. `uniform_tail` includes real thresholds down to zero. `finite_summation` and `moment_from_tail` prove the exponential moment by a finite identity and geometric domination.
* `select_all` uses one set of pivots for all shorter character products. [Bands](Twists/Bands.lean) partitions the retained primes. [ShortSum](Twists/ShortSum.lean) and [BandNorms](Twists/BandNorms.lean) recover three powers of $\log R$ in the variance of a band near the upper endpoint. [Orders](Twists/Orders.lean) allocates a growing order to each band. `Band.Regime.summed` and `Band.endpoint_tail` combine the probability estimates. [Critical](Twists/Critical.lean) includes both endpoints and the algebraic versions `Band.algebraic_edge` and `Band.algebraic_weight` under `WeakBSD`.
* `mertens` and `prime_over` prove the two prime harmonic bounds. `square_value` proves the two-sided estimate after the split at $T^{10}$. The main inequality uses the one-sided `square_half`. `first_moment` treats each fixed $0<\rho<2\sigma$. `optimized_mean` chooses the support as a function of the requested precision. `odd_floor` converts mean rank into a proportion.
* [RateSupport](Twists/RateSupport.lean) chooses a support length depending on $T$. `Precise.odd_rate` retains the individual losses in terms of the conductor and the selected field degree. [Quantified](Twists/Quantified.lean) gives the two uniform rates.
* [TwoRows](Twists/TwoRows.lean) and [IntegralBound](Twists/IntegralBound.lean) prove a reflection inequality using only positive definiteness on two finite rows of points. [TrianglePositive](Twists/TrianglePositive.lean) proves positive definiteness by integration of squared sums of interval indicators. `Turan.extremal` and `Turan.conductor_term` prove the fixed-support integral optimum and its effect on the conductor term. The general explicit formula for other tests is discussed in the paper.
* `cyclotomic_budget` verifies the growth condition from the classical degree and discriminant inequalities. `union_interval` transfers common bounds to disjoint unions using actual counts. The identification of cyclotomic Frobenius with residue classes is classical input in the paper.

## Independent verification

Use an installed Lean 4.24.0 and a built Mathlib v4.24.0 with its package dependencies. Set `LEAN_PATH` to the compiled library directories, separated by the system path separator. An equivalent `-MathlibPath` argument is accepted. The search path must be free of prebuilt project modules. Select a Lean binary with `-Lean` if needed.

From this directory use either PowerShell 7 or Windows PowerShell 5.1.

```powershell
pwsh -NoProfile -File ./verify.ps1
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1
```

1. The script checks the complete relative SHA-256 inventory. `-HashesOnly` stops there. Preserve UTF-8 and LF. The manifest covers every file in this directory except itself.
2. It compiles the 112 modules under `Twists` and [Conventions.lean](Conventions.lean) in dependency order with `--trust=0 -DwarningAsError=true`. It creates an empty build directory under the sibling `work` directory, which must be writable, and removes that build directory on exit. `-Threads` sets the Lean thread count.
3. [Check.lean](Check.lean) prints the project definitions, signatures and the dependencies of all 496 named proofs. The verifier checks their names, order, number and permitted foundations against the sources.
4. [Kernel.lean](Kernel.lean) starts with library imports at trust level zero and replays 1,164 distinct declarations from 113 modules. The five repeated theorem entries must match in type, level parameters and proof term. The combined foundation list must be exactly `propext`, `Classical.choice` and `Quot.sound`.
5. The LF-normalized transcript must match [verify.log](verify.log) byte for byte. The verifier rechecks [files.sha256](files.sha256). Maintainers can regenerate both files after a successful build with `-Refresh`. Independent verification uses the default mode.

See the [notices](../THIRD_PARTY_NOTICES.md) for the verification drivers and adapted elementary estimates.
