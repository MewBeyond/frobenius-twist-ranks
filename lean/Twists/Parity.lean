import Twists.Mean
import Twists.Event

open Finset Real Filter

namespace Twist

noncomputable def Params.share (P : Params) := 5/4 - P.d/(4*P.sigma)

theorem parity_floor {n : ℕ} (h : (-1 : ℤ)^n = -1) :
    3 - 2*flag (n = 1) ≤ (n : ℝ) := by
  by_cases a : n = 1
  · norm_num [a]
  rw [flag_no a,mul_zero,sub_zero]
  have : 3 ≤ n := by
    by_contra z
    have t : n = 0 ∨ n = 2 := by omega
    rcases t with e|e <;> norm_num [e] at h
  exact_mod_cast this

theorem odd_floor {P : Params} {w : Window} {E : Curve}
    (h : Window.Admissible P w) (hs : w.sample.Nonempty)
    (root : RootLaw w E) (f : Force w E (-1)) :
    3 - 2*prob w.sample (fun p => E.rank p = 1) ≤ rankMean w E := by
  have j := avg_mono (s := w.sample) (f := fun p => 3 - 2*flag (E.rank p = 1))
    (g := fun p => (E.rank p : ℝ)) (fun _ hp => parity_floor (odd_at h root f hp))
  rwa [avg_sub,avg_scale,avg_const hs] at j

theorem share_positive (P : Params) :
    0 < P.share ↔ 9/10 + P.lam + P.kappa/5 < P.theta := by
  have s := P.sigma_pos
  rw [Params.share,sub_pos,div_lt_iff₀ (by positivity)]
  unfold Params.d Params.sigma
  constructor <;> intro h <;> linarith only [h]

theorem fixed_share (P : Params) (hk : P.kappa = 0) (hl : P.lam = 0)
    (ht : P.theta = 1) : P.share = 1/4 := by
  norm_num [Params.share,Params.d,Params.sigma,hk,hl,ht]

theorem theorem2 (P : Params) {ε : ℝ} (he : 0 < ε) :
    ∃ T₀ : ℝ, ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → Symmetric P w E →
      RootLaw w E → Force w E (-1) →
        w.sample.Nonempty ∧
        P.share - ε ≤ prob w.sample (fun p => E.rank p = 1) := by
  obtain ⟨t,g⟩ := optimized_mean P he
  obtain ⟨u,b⟩ := eventually_atTop.mp P.bias_small
  refine ⟨max t u,?_⟩
  intro w hw E h y root f
  obtain ⟨ht,hu⟩ := max_le_iff.mp hw
  have hs := (h.data.size h.smooth (b w.T hu)).pos
  refine ⟨hs,?_⟩
  have eq : P.d/(2*P.sigma) = 2*(P.d/(4*P.sigma)) := by ring
  unfold Params.share
  linarith only [eq,g w ht E h y,odd_floor h.data hs root f]

theorem theorem2_gzk (P : Params) {ε : ℝ} (he : 0 < ε) :
    ∃ T₀ : ℝ, ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → Symmetric P w E →
      RootLaw w E → Force w E (-1) → GZK w E →
        w.sample.Nonempty ∧
        P.share - ε ≤ prob w.sample (fun p =>
          E.rank p = 1 ∧ E.algebraic p = 1 ∧ E.finiteSha p) := by
  obtain ⟨u,g⟩ := theorem2 P he
  refine ⟨u,?_⟩
  intro w hw E h y root f z
  obtain ⟨a,b⟩ := g w hw E h y root f
  exact ⟨a,b.trans (prob_mono fun p hp j => ⟨j,z p hp j⟩)⟩

end Twist
