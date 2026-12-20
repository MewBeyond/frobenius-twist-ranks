import Twists.Choice
import Twists.Decay

open Real Filter

namespace Twist
namespace Choice

variable {P : Params} {b R T : ℝ} (a : Choice P b)

lemma length_eq (hr : 0 < R) (T : ℝ) : a.length R T * R = a.A*T :=
  div_mul_cancel₀ _ hr.ne'

lemma moment_bound (hr : 0 ≤ R) : (a.moment R : ℝ) ≤ a.slope*R :=
  Nat.floor_le (mul_nonneg a.slope_pos.le hr)

lemma moment_le (hr : 0 ≤ R) : (a.moment R : ℝ) ≤ R :=
  (a.moment_bound hr).trans (mul_le_of_le_one_left hr a.slope_one.le)

lemma length_lower (hr : 0 < R) (ht : R ≤ T) : 1 ≤ a.length R T := by
  rw [length,le_div_iff₀ hr,one_mul]
  exact ht.trans (le_mul_of_one_le_left (hr.le.trans ht) a.A_one.le)

lemma length_upper (hr : a.A < R) (ht : 0 < T) : a.length R T < T := by
  rw [length,div_lt_iff₀ (a.A_pos.trans hr),mul_comm T]
  exact mul_lt_mul_of_pos_right hr ht

lemma length_gap (hr : 0 < R) (ht : 0 ≤ T) (h : a.A/a.gap ≤ R) :
    a.length R T ≤ a.gap*T := by
  rw [length,div_le_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ a.gap_pos).mp h) ht]

theorem budget (hr : 0 < R) (ht : R ≤ T) :
    (a.moment R : ℝ) * a.length R T ≤ a.slope*a.A*T := by
  apply (mul_le_mul_of_nonneg_right (a.moment_bound hr.le)
    (zero_le_one.trans (a.length_lower hr ht))).trans
  rw [mul_assoc, mul_comm R, a.length_eq hr,mul_assoc]

theorem product_limit (hr : 0 < R) (ht : R ≤ T) :
    2*(a.moment R : ℝ)*a.length R T < T := by
  linarith only [a.budget hr ht,mul_lt_mul_of_pos_right a.room (hr.trans_le ht),
    mul_le_mul_of_nonneg_right P.sigma_half (hr.le.trans ht)]

theorem absorption (hr : 0 < R) (ht : R ≤ T)
    (hs : P.bias T * exp (a.slope*a.A*T) ≤ 1) :
    P.bias T * exp ((a.moment R : ℝ)*a.length R T) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (a.budget hr ht)) (P.bias_pos T).le).trans hs

theorem growing_order {s : ℝ} (h : s < a.slope) :
    ∀ᶠ R : ℝ in atTop, s*R ≤ (a.moment R : ℝ) := by
  filter_upwards [eventually_ge_atTop (1/(a.slope-s))] with R hr
  unfold moment
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hr,Nat.lt_floor_add_one (a.slope*R)]

end Choice
end Twist
