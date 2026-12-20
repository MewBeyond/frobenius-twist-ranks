import Twists.EdgeTail
import Twists.Exponential

open Finset Real Filter

namespace Twist
namespace Band

noncomputable def weight (P : Params) (c A x : ℝ) :=
  exp (P.exponent*x*log (2+x) + c*x*log (log (3+x)) + A*x)

variable {P : Params} {x K c A : ℝ}

lemma first_shift (hx : 3 ≤ x) : log (2+x) ≤ log 2 + log x := by
  have p : 0 < x := by linarith only [hx]
  rw [← log_mul (by norm_num) p.ne']
  exact log_le_log (by positivity) (by linarith only [hx])

lemma second_shift (hx : 3 ≤ x) : log (log (3+x)) ≤ log 2 + log (log x) := by
  have p : 0 < x := by linarith only [hx]
  have r := log_pos (by linarith only [hx] : 1 < x)
  rw [← log_mul (by norm_num) r.ne']
  apply log_le_log (log_pos (by linarith only [hx]))
  have a := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith only [hx] : 2 ≤ x)
  have e := log_le_log (by positivity : 0 < 3+x) (by linarith only [hx] : 3+x ≤ 2*x)
  rw [log_mul (by norm_num) p.ne'] at e
  linarith only [a,e]

/-- A scalar sufficient condition for summing against the tail. -/
def Saving (P : Params) (K c A : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, K+A+(P.exponent+c)*log 2+1 ≤ (P.exponent-c)*log (log x)

lemma below (K A : ℝ) (hc : c < P.exponent) : Saving P K c A := by
  unfold Saving
  let u := (K+A+(P.exponent+c)*log 2+1)/(P.exponent-c)
  filter_upwards [eventually_ge_atTop (exp (exp u)),eventually_gt_atTop 1] with y hy h
  rw [mul_comm (P.exponent-c),← div_le_iff₀ (sub_pos.mpr hc),le_log_iff_exp_le (log_pos h),
    le_log_iff_exp_le (zero_lt_one.trans h)]
  exact hy

lemma at_edge (P : Params) (K : ℝ) :
    Saving P K P.exponent (-(K+2*P.exponent*log 2+1)) := by
  unfold Saving
  exact Eventually.of_forall fun x => by linarith

lemma paid (hx : 3 ≤ x) (hc : 0 ≤ c)
    (h : K+A+(P.exponent+c)*log 2+1 ≤ (P.exponent-c)*log (log x)) :
    weight P c A x * edge P K x ≤ exp (-x) := by
  have p : 0 < x := by linarith only [hx]
  rw [weight,edge,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (first_shift hx) (mul_pos P.exponent_pos p).le,
    mul_le_mul_of_nonneg_left (second_shift hx) (mul_nonneg hc p.le),
    mul_le_mul_of_nonneg_right h p.le]

end Band
end Twist
