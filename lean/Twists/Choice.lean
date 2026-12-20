import Twists.Parameters

open Real Filter

namespace Twist

noncomputable def Params.exponent (P : Params) := P.sigma/P.d

lemma Params.exponent_pos (P : Params) : 0 < P.exponent := div_pos P.sigma_pos P.d_pos

/-- A support numerator and a slope for the integer moment order. -/
structure Choice (P : Params) (b : ℝ) where
  A : ℝ
  slope : ℝ
  target : 0 < b
  support : P.d < A
  margin : b < slope
  room : slope*A < P.sigma

variable {P : Params} {b : ℝ}

theorem choose_order (hb : 0 < b) (ha : b < P.exponent) : Nonempty (Choice P b) := by
  have h : b*P.d < P.sigma := (lt_div_iff₀ P.d_pos).mp ha
  obtain ⟨A,a,hA⟩ := exists_between
    (show P.d < P.sigma/b by rw [lt_div_iff₀ hb,mul_comm]; exact h)
  have pa := P.d_pos.trans a
  obtain ⟨α,c,d⟩ := exists_between
    (show b < P.sigma/A by rw [lt_div_iff₀ pa,mul_comm]; exact (lt_div_iff₀ hb).mp hA)
  exact ⟨⟨A,α,hb,a,c,(lt_div_iff₀ pa).mp d⟩⟩

namespace Choice

variable (a : Choice P b)

noncomputable def gap := (a.A - P.d)/4
noncomputable def moment (R : ℝ) := ⌊a.slope*R⌋₊
noncomputable def length (R T : ℝ) := a.A*T/R
noncomputable def majorant := (32*a.A^2 + 48^2)/a.gap^2

lemma gap_pos : 0 < a.gap := by unfold gap; linarith only [a.support]
lemma A_pos : 0 < a.A := P.d_pos.trans a.support
lemma A_one : 1 < a.A := by linarith only [a.support,P.d_two]
lemma slope_pos : 0 < a.slope := a.target.trans a.margin
lemma slope_one : a.slope < 1 := by
  linarith only [a.room,P.sigma_half,le_mul_of_one_le_right a.slope_pos.le a.A_one.le]

lemma majorant_pos : 0 < a.majorant := by
  have := a.gap_pos
  unfold majorant
  positivity

theorem order_parameters : ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ η < P.sigma ∧
    a.A = P.d*(1+δ) ∧ a.slope = (P.sigma-η)/a.A := by
  have d := P.d_pos
  have s := a.A_pos
  refine ⟨a.A/P.d-1,P.sigma-a.slope*a.A,sub_pos.mpr ((one_lt_div d).mpr a.support),
    sub_pos.mpr a.room,sub_lt_self _ (mul_pos a.slope_pos s),?_,?_⟩
  · field_simp
    ring
  · rw [sub_sub_cancel,mul_div_cancel_right₀ _ s.ne']

end Choice

end Twist
