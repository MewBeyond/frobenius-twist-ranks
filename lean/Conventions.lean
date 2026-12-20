import Twists.Critical
import Twists.Optimal
import Twists.Parity
import Twists.Progressions
import Twists.Quantified
import Twists.SizeLimit
import Twists.SquareValue
import Twists.Tails
import Twists.Unions

open Finset Real

namespace Twist.Article

/-- The constants and threshold precede every arithmetic datum.
The field presentation, the length H and the conductor are in Data.
A choice of none allows the whole class. -/
theorem rank_tails (P : Params) {ε : ℝ} (he : 0 < ε) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧
    ∀ X ≥ X₀, ∀ (w : Window) (E : Curve) (s : Option ℤ), Data P X w E s →
      w.sample.Nonempty ∧ ∀ R : ℕ, 2 ≤ R →
      ({p | p ∈ w.sample ∧ R ≤ E.rank p}.ncard : ℝ) / w.sample.card ≤
        C * exp (-((P.theta-1/2-P.lam)/(2+P.kappa)-ε)*(R*log R)) := by
  obtain ⟨C,t,k,g⟩ := theorem1 P he
  refine ⟨C,max 3 (exp (max 1 t)),k,le_max_left _ _,?_⟩
  intro X hx w E s h
  obtain ⟨ht,d⟩ := time_bound h (max_le_iff.mp hx).2
  obtain ⟨a,b⟩ := g w ht E d
  exact ⟨a,fun R hr => (counting w.sample (fun p => R ≤ E.rank p)).symm.le.trans (b R hr)⟩

theorem moments (P : Params) {c : ℝ} (hc : 0 < c)
    (h : c < (P.theta-1/2-P.lam)/(2+P.kappa)) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧
    ∀ X ≥ X₀, ∀ (w : Window) (E : Curve) (s : Option ℤ), Data P X w E s →
      w.sample.Nonempty ∧
      (∑ p ∈ w.sample, exp (c*E.rank p*log (2+E.rank p))) / w.sample.card ≤ C := by
  obtain ⟨C,t,k,g⟩ := theorem1_moment (P := P) hc h
  refine ⟨C,max 3 (exp (max 1 t)),k,le_max_left _ _,?_⟩
  intro X hx w E s j
  obtain ⟨ht,d⟩ := time_bound j (max_le_iff.mp hx).2
  exact g w ht E d

theorem refined_tail (P : Params) :
    ∃ K X₀ : ℝ, 0 < K ∧ 3 ≤ X₀ ∧
    ∀ X ≥ X₀, ∀ (w : Window) (E : Curve) (s : Option ℤ), Data P X w E s →
      w.sample.Nonempty ∧ ∀ R : ℝ, 2 ≤ R →
      ({p | p ∈ w.sample ∧ R ≤ E.rank p}.ncard : ℝ) / w.sample.card ≤
        exp (K*R - (P.theta-1/2-P.lam)/(2+P.kappa)*R*(log R + log (log R))) := by
  obtain ⟨C,t,k,g⟩ := Band.endpoint_tail P
  refine ⟨C,max 3 (exp (max 1 t)),k,le_max_left _ _,?_⟩
  intro X hx w E s h
  obtain ⟨ht,d⟩ := time_bound h (max_le_iff.mp hx).2
  obtain ⟨a,b⟩ := g w ht E d
  exact ⟨a,fun R hr => (counting w.sample (fun p => R ≤ E.rank p)).symm.le.trans (b R hr)⟩

theorem critical_moments (P : Params) {c : ℝ} (hc : 0 ≤ c)
    (h : c < (P.theta-1/2-P.lam)/(2+P.kappa)) (A : ℝ) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧
    ∀ X ≥ X₀, ∀ (w : Window) (E : Curve) (s : Option ℤ), Data P X w E s →
      w.sample.Nonempty ∧
      (∑ p ∈ w.sample, exp ((P.theta-1/2-P.lam)/(2+P.kappa)*E.rank p*log (2+E.rank p)
        + c*E.rank p*log (log (3+E.rank p)) + A*E.rank p)) / w.sample.card ≤ C := by
  obtain ⟨C,t,k,g⟩ := Band.endpoint_moment (P := P) hc h A
  refine ⟨C,max 3 (exp (max 1 t)),k,le_max_left _ _,?_⟩
  intro X hx w E s j
  obtain ⟨ht,d⟩ := time_bound j (max_le_iff.mp hx).2
  exact g w ht E d

theorem double_endpoint (P : Params) :
    ∃ D C X₀ : ℝ, 0 < D ∧ 0 < C ∧ 3 ≤ X₀ ∧
    ∀ X ≥ X₀, ∀ (w : Window) (E : Curve) (s : Option ℤ), Data P X w E s →
      w.sample.Nonempty ∧
      (∑ p ∈ w.sample, exp (P.exponent*E.rank p*log (2+E.rank p)
        + P.exponent*E.rank p*log (log (3+E.rank p)) - D*E.rank p)) / w.sample.card ≤ C := by
  obtain ⟨D,C,t,k,v,g⟩ := Band.both_critical P
  refine ⟨D,C,max 3 (exp (max 1 t)),k,v,le_max_left _ _,?_⟩
  intro X hx w E s j
  obtain ⟨ht,d⟩ := time_bound j (max_le_iff.mp hx).2
  simpa only [Band.weight,avg,neg_mul,sub_eq_add_neg] using g w ht E d

theorem odd_classes (P : Params) {ε : ℝ} (he : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ (w : Window) (E : Curve),
      Data P X w E (some (-1)) → Symmetric P w E → RootLaw w E →
      w.sample.Nonempty ∧
        5/4 - (2+P.kappa)/(4*(P.theta-1/2-P.lam)) - ε ≤
          ({p | p ∈ w.sample ∧ E.rank p = 1}.ncard : ℝ) / w.sample.card := by
  obtain ⟨t,g⟩ := theorem2 P he
  refine ⟨max 3 (exp (max 1 t)),le_max_left _ _,?_⟩
  intro X hx w E j y r
  obtain ⟨ht,d⟩ := time_bound j (max_le_iff.mp hx).2
  obtain ⟨a,b⟩ := g w ht E d y r j.odd
  exact ⟨a,b.trans (counting _ _).le⟩

theorem quantified_odd (P : Params) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ (w : Window) (E : Curve),
      Data P X w E (some (-1)) → Symmetric P w E → RootLaw w E →
      w.sample.Nonempty ∧
        5/4 - (2+P.kappa)/(4*(P.theta-1/2-P.lam)) - C*√((1+log (log X))/log X) ≤
          ({p | p ∈ w.sample ∧ E.rank p = 1}.ncard : ℝ) / w.sample.card := by
  obtain ⟨C,t,p,g⟩ := Precise.general_rate P
  refine ⟨C,max 3 (exp (max 1 t)),p,le_max_left _ _,?_⟩
  intro X hx w E j y r
  obtain ⟨ht,d⟩ := time_bound j (max_le_iff.mp hx).2
  obtain ⟨a,b⟩ := g w ht E d y r j.odd
  rw [j.time] at b
  exact ⟨a,b.trans (counting _ _).le⟩

theorem dyadic_odd (P : Params) (hk : P.kappa = 0) (hl : P.lam = 0) (hθ : P.theta = 1) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ (w : Window) (E : Curve),
      Data P X w E (some (-1)) → Symmetric P w E → RootLaw w E →
      w.sample.Nonempty ∧
        1/4 - C*((1+log (log X))/log X) ≤
          ({p | p ∈ w.sample ∧ E.rank p = 1}.ncard : ℝ) / w.sample.card := by
  obtain ⟨C,t,p,g⟩ := Precise.low_growth P hk hl
  refine ⟨C,max 3 (exp (max 1 t)),p,le_max_left _ _,?_⟩
  intro X hx w E j y r
  obtain ⟨ht,d⟩ := time_bound j (max_le_iff.mp hx).2
  obtain ⟨a,b⟩ := g w ht E d y r j.odd
  rw [j.time,fixed_share P hk hl hθ] at b
  exact ⟨a,b.trans (counting _ _).le⟩

theorem odd_joint (P : Params) {ε : ℝ} (he : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ (w : Window) (E : Curve),
      Data P X w E (some (-1)) → Symmetric P w E → RootLaw w E → GZK w E →
      w.sample.Nonempty ∧
        5/4 - (2+P.kappa)/(4*(P.theta-1/2-P.lam)) - ε ≤
          ({p | p ∈ w.sample ∧ E.rank p = 1 ∧ E.algebraic p = 1 ∧ E.finiteSha p}.ncard : ℝ)
            / w.sample.card := by
  obtain ⟨t,g⟩ := theorem2_gzk P he
  refine ⟨max 3 (exp (max 1 t)),le_max_left _ _,?_⟩
  intro X hx w E j y r z
  obtain ⟨ht,d⟩ := time_bound j (max_le_iff.mp hx).2
  obtain ⟨a,b⟩ := g w ht E d y r j.odd z
  exact ⟨a,b.trans (counting _ _).le⟩

/-- Every quantitative rank-one bound transfers without any change in
its error, since the two sample subsets coincide. -/
theorem joint_identity {w : Window} {E : Curve} (z : GZK w E) :
    {p | p ∈ w.sample ∧ E.rank p = 1 ∧ E.algebraic p = 1 ∧ E.finiteSha p} =
      {p | p ∈ w.sample ∧ E.rank p = 1} := by
  ext p
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,z p h.1 h.2⟩⟩

theorem joint_rate (P : Params) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ (w : Window) (E : Curve),
      Data P X w E (some (-1)) → Symmetric P w E → RootLaw w E → GZK w E →
      w.sample.Nonempty ∧
        5/4 - (2+P.kappa)/(4*(P.theta-1/2-P.lam)) - C*√((1+log (log X))/log X) ≤
          ({p | p ∈ w.sample ∧ E.rank p = 1 ∧ E.algebraic p = 1 ∧ E.finiteSha p}.ncard : ℝ)
            / w.sample.card := by
  obtain ⟨C,t,p,q,g⟩ := quantified_odd P
  refine ⟨C,t,p,q,?_⟩
  intro X hx w E j y r z
  rw [joint_identity z]
  exact g X hx w E j y r

theorem joint_dyadic (P : Params) (hk : P.kappa = 0) (hl : P.lam = 0) (hθ : P.theta = 1) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ (w : Window) (E : Curve),
      Data P X w E (some (-1)) → Symmetric P w E → RootLaw w E → GZK w E →
      w.sample.Nonempty ∧
        1/4 - C*((1+log (log X))/log X) ≤
          ({p | p ∈ w.sample ∧ E.rank p = 1 ∧ E.algebraic p = 1 ∧ E.finiteSha p}.ncard : ℝ)
            / w.sample.card := by
  obtain ⟨C,t,p,q,g⟩ := dyadic_odd P hk hl hθ
  refine ⟨C,t,p,q,?_⟩
  intro X hx w E j y r z
  rw [joint_identity z]
  exact g X hx w E j y r

theorem algebraic_identity {w : Window} {E : Curve} (h : WeakBSD w E) (R : ℝ) :
    {p | p ∈ w.sample ∧ R ≤ E.algebraic p} = {p | p ∈ w.sample ∧ R ≤ E.rank p} := by
  ext p
  simp only [Set.mem_setOf_eq]
  exact and_congr_right fun hp => by rw [h p hp]

theorem fixed_bounds (P : Params) (hk : P.kappa = 0) (hl : P.lam = 0) (ht : P.theta = 1) :
    P.exponent = 1/4 ∧ P.share = 1/4 := by
  refine ⟨?_,fixed_share P hk hl ht⟩
  norm_num [Params.exponent,Params.d,Params.sigma,hk,hl,ht]

theorem normalization {P : Params} {X : ℝ} {w : Window} {E : Curve} {s : Option ℤ}
    (h : Data P X w E s) (hx : exp 1 ≤ X) :
    |w.sample.card - (w.chosen.size : ℝ) / w.chosen.degree *
      (∫ v in X..X+w.H, (log v)⁻¹)| ≤
        (w.chosen.size : ℝ) / w.chosen.degree * P.width (log X) / log X := by
  have v := equal_weights (h.admissible hx) h.smooth.specialize
  rw [h.time,exp_log ((exp_pos _).trans_le hx)] at v
  exact v

theorem character_normalization {p i : ℕ} [hp : Fact p.Prime] [hi : Fact i.Prime]
    (p₂ : p ≠ 2) (i₂ : i ≠ 2) :
    legendreSym i ((-1 : ℤ)^((p-1)/2)*p) = legendreSym p i := by
  simpa only [at_prime,star] using reciprocity hp.out p₂ hi.out i₂

theorem conditional_rank_transfer {w : Window} {E : Curve} (b : WeakBSD w E)
    (f : ℕ → ℝ) :
    (∑ p ∈ w.sample, f (E.algebraic p)) / w.sample.card =
      (∑ p ∈ w.sample, f (E.rank p)) / w.sample.card := by
  exact congrArg (fun x : ℝ => x / w.sample.card)
    (sum_congr rfl fun p hp => congrArg f (b p hp))

end Twist.Article
