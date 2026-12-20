import Twists.RateCost
import Twists.Parity

open Real Finset Filter

namespace Twist
namespace Precise

noncomputable def constant (P : Params) :=
  (fixedCost P + 96 + (P.d/(2*P.sigma))*(2*(P.B+3))) / P.sigma

lemma constant_pos (P : Params) : 0 < constant P := by
  have q := P.sigma_pos
  have e := P.K_pos
  have v := P.sym_nonneg
  have a : 0 < P.B+3 := by linarith only [P.hb]
  have d := P.d_pos
  unfold constant fixedCost
  positivity

variable {P : Params} {w : Window} {E : Curve}

lemma divide (h : Window.Admissible P w) (u : P.sigma*w.T ≤ length P w.T)
    (m : rankMean w E*length P w.T ≤
      P.d*w.T + length P w.T/2 + fixedCost P*noise w + 96) :
    rankMean w E ≤ P.d/(2*P.sigma) + 1/2 + constant P*noise w/w.T := by
  have q := P.sigma_pos
  have t := h.t_pos
  have a : 0 < P.B+3 := by linarith only [P.hb]
  have d := P.d_pos
  have n := noise_one h
  have r := zero_lt_one.trans_le n
  let b := P.d/(2*P.sigma)
  have e : b * length P w.T = P.d*w.T - b * (2*(P.B+3))*log w.T := by
    unfold b length
    field_simp
  have g : 0 < b * (2*(P.B+3)) := by unfold b; positivity
  have x : (fixedCost P + 96 + b*(2*(P.B+3)))*noise w =
      (constant P*noise w/w.T) * (P.sigma*w.T) := by
    unfold constant b
    field_simp
  have y := mul_le_mul_of_nonneg_left u
    (div_pos (mul_pos (constant_pos P) r) t).le
  apply le_of_mul_le_mul_right _ ((mul_pos q t).trans_le u)
  change _ ≤ (b+1/2+_)*_
  linarith only [x,y,m,e,n,mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left zero_le_one).trans (noise_log w)) g.le]

theorem mean_rate (P : Params) :
    ∃ T₀ : ℝ, ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → Symmetric P w E →
      w.sample.Nonempty ∧
        rankMean w E ≤ P.d/(2*P.sigma) + 1/2 + constant P*noise w/w.T := by
  obtain ⟨t,f⟩ := eventually_atTop.mp (available P)
  refine ⟨t,?_⟩
  intro w hw E h y
  obtain ⟨ht,hb,a,b,u,z⟩ := f _ hw
  obtain ⟨s,v⟩ := cost_mean h y ht hb a b z
  exact ⟨s,divide h.data u v⟩

theorem odd_rate (P : Params) :
    ∃ T₀ : ℝ, ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → Symmetric P w E →
      RootLaw w E → Force w E (-1) → w.sample.Nonempty ∧
      P.share - (constant P/2)*noise w/w.T ≤ prob w.sample (fun p => E.rank p = 1) := by
  obtain ⟨t,f⟩ := mean_rate P
  refine ⟨t,?_⟩
  intro w hw E h y root force
  obtain ⟨s,v⟩ := f w hw E h y
  refine ⟨s,?_⟩
  have e : P.d/(2*P.sigma) = 2*(P.d/(4*P.sigma)) := by ring
  have a : constant P*noise w/w.T = 2*((constant P/2)*noise w/w.T) := by ring
  unfold Params.share
  linarith only [v,e,a,odd_floor h.data s root force]

end Precise
end Twist
