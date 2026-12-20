import Twists.Decay
import Twists.Linear

open Real Filter

namespace Twist

/-- Common hypotheses for analytic ranks. The local, smooth and
explicit-formula estimates all precede the prime selection. -/
structure Core (P : Params) (w : Window) (E : Curve) : Prop where
  data : Window.Admissible P w
  smooth : Window.Chebotarev P w
  lifts : QuadraticLifts w
  localData : Local w E
  formula : Explicit P w E

variable {P : Params} {w : Window} {E : Curve} {ρ ε : ℝ}

theorem mean_bound (h : Core P w E) (y : Symmetric P w E)
    (ht : 2 ≤ w.T) (hr : 0 < ρ) (hr' : ρ < 2*P.sigma)
    (hu : 1/ρ ≤ w.T) (hb : P.bias w.T ≤ 1)
    (hf : P.bias w.T * exp (ρ/2*w.T) ≤ 1)
    (hd : (P.fine+96)*loss w.T ≤ ε*ρ*w.T) :
    rankMean w E ≤ P.d/ρ + 1/2 + ε := by
  have a := h.data
  have ut : ρ*w.T < w.T :=
    mul_lt_of_lt_one_left a.t_pos (by linarith only [hr',P.sigma_half])
  have u : 1 ≤ ρ*w.T := by rw [mul_comm]; exact (div_le_iff₀ hr).mp hu
  obtain ⟨D,d⟩ := select_primes a h.smooth h.lifts hb (zero_le_one.trans u)
  rw [div_mul_eq_mul_div] at hf
  have m := mean_detector a h.localData h.formula y (a.size h.smooth hb).pos ht u ut d hf
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le u)
  have eq : P.d/ρ*(ρ*w.T) = P.d*w.T := by field_simp
  linarith only [eq,m,hd,one_le_loss a.time]

theorem first_moment (hr : 0 < ρ) (hr' : ρ < 2*P.sigma) (he : 0 < ε) :
    ∃ T₀ : ℝ, ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → Symmetric P w E →
      rankMean w E ≤ P.d/ρ + 1/2 + ε := by
  have a := P.shift_small (show ρ/2 < P.sigma by linarith only [hr'])
  have b := scaled_loss_small (show 0 < P.fine+96 by linarith only [P.fine_pos]) (mul_pos he hr)
  obtain ⟨T₀,g⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and ((eventually_ge_atTop (1/ρ)).and (P.bias_small.and (a.and b))))
  refine ⟨T₀,?_⟩
  intro w hw E h y
  obtain ⟨ht,hu,hb,hf,hd⟩ := g w.T hw
  exact mean_bound h y ht hr hr' hu hb hf hd

theorem optimized_mean (P : Params) (he : 0 < ε) :
    ∃ T₀ : ℝ, ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → Symmetric P w E →
      rankMean w E ≤ P.d/(2*P.sigma) + 1/2 + 2*ε := by
  have d := P.d_pos
  have s := P.sigma_pos
  let ρ := 2*P.sigma*P.d / (P.d+2*P.sigma*ε)
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ < 2*P.sigma := by
    unfold ρ
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) (by positivity)
  have eq : P.d/ρ = P.d/(2*P.sigma) + ε := by unfold ρ; field_simp
  obtain ⟨T₀,g⟩ := first_moment hr hr' he
  exact ⟨T₀,fun w hw E h y => by linarith only [eq,g w hw E h y]⟩

end Twist
