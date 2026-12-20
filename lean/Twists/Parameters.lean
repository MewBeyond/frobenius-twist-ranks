import Twists.Quadratic

open Real

namespace Twist

/-- Fixed real parameters. K is a common majorant of all the fixed constants. -/
structure Params where
  kappa : ℝ
  lam : ℝ
  theta : ℝ
  B : ℝ
  K : ℝ
  hk : 0 ≤ kappa
  hl : 0 ≤ lam
  ht : 1/2 + lam < theta
  ht' : theta ≤ 1
  hb : 2 ≤ B
  hc : 1 ≤ K

namespace Params

noncomputable def sigma (P : Params) := P.theta - 1/2 - P.lam
noncomputable def d (P : Params) := 2 + P.kappa
noncomputable def level (P : Params) := 1 + P.K + P.kappa
noncomputable def scale (P : Params) (T : ℝ) := exp (P.lam*T + P.B*log T)
noncomputable def extra (P : Params) := 6*(5+P.level)*P.K
noncomputable def budget (P : Params) (T : ℝ) := P.extra * P.scale T
noncomputable def fee (P : Params) := 20*P.K+5+P.level
noncomputable def width (P : Params) (T : ℝ) := error P.K P.level T (P.budget T)
noncomputable def bias (P : Params) (T : ℝ) :=
  4 * P.fee * P.extra * exp ((P.B+1)*log T-P.sigma*T)
noncomputable def pivotCap (P : Params) := 2*(P.extra + P.lam + P.B)

variable (P : Params)

lemma sigma_pos : 0 < P.sigma := by unfold sigma; linarith only [P.ht]
lemma sigma_half : P.sigma ≤ 1/2 := by unfold sigma; linarith only [P.ht',P.hl]
lemma d_two : 2 ≤ P.d := by unfold d; linarith only [P.hk]
lemma d_pos : 0 < P.d := by linarith only [P.d_two]
lemma K_pos : 0 < P.K := zero_lt_one.trans_le P.hc
lemma level_one : 1 ≤ P.level := by unfold level; linarith only [P.hk,P.hc]
lemma level_pos : 0 < P.level := zero_lt_one.trans_le P.level_one
lemma extra_one : 1 ≤ P.extra := by
  unfold extra
  exact one_le_mul_of_one_le_of_one_le (by linarith only [P.level_one]) P.hc
lemma pivot_one : 1 ≤ P.pivotCap := by
  unfold pivotCap
  linarith only [P.extra_one,P.hl,P.hb]
lemma fee_pos : 0 < P.fee := by unfold fee; linarith only [P.hc,P.level_pos]
lemma bias_pos (T : ℝ) : 0 < P.bias T := by
  have a := P.fee_pos
  have b := zero_lt_one.trans_le P.extra_one
  unfold bias
  positivity

lemma budget_pos (T : ℝ) : 0 < P.budget T :=
  mul_pos (zero_lt_one.trans_le P.extra_one) (exp_pos _)

lemma width_pos {T : ℝ} (ht : 1 ≤ T) : 0 < P.width T :=
  mul_pos (mul_pos (mul_pos P.fee_pos (exp_pos _)) (zero_lt_one.trans_le ht)) (P.budget_pos T)

lemma bias_identity {T : ℝ} (ht : 1 ≤ T) :
    4 * P.width T / exp (P.theta*T) = P.bias T := by
  have h : exp (T/2)*T*exp (P.lam*T+P.B*log T) / exp (P.theta*T) =
      exp ((P.B+1)*log T-P.sigma*T) := by
    rw [show (P.B+1)*log T-P.sigma*T =
      T/2+log T+(P.lam*T+P.B*log T)-P.theta*T by unfold sigma; ring,
      exp_sub,exp_add (T/2+log T),exp_add (T/2),exp_log (zero_lt_one.trans_le ht)]
  unfold bias
  rw [← h]
  unfold width error budget fee scale
  ring

end Params

end Twist
