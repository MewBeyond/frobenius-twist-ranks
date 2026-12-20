import Twists.Support

open Real

namespace Twist
namespace Choice

variable {P : Params} {b R T : ℝ} (a : Choice P b)

lemma scale_id (hr : 0 < R) (T : ℝ) :
    a.majorant / R * (a.gap*T)^2 = (32*a.A^2 + 48^2)*T^2/R := by
  have := a.gap_pos
  unfold majorant
  field_simp

lemma control_variance (hr : 0 < R) (T : ℝ) :
    32 * a.moment R * a.length R T ^ 2 ≤ a.majorant / R * (a.gap*T)^2 := by
  rw [a.scale_id hr,le_div_iff₀ hr]
  have q := mul_le_mul_of_nonneg_right (a.moment_le hr.le)
    (mul_nonneg (sq_nonneg (a.length R T)) hr.le)
  have e := congrArg (fun x : ℝ => x^2) (a.length_eq hr T)
  dsimp at e
  linarith only [q,e,sq_nonneg T]

lemma control_mass (hr : 0 < R) (ht : R ≤ T) (ht' : 1 ≤ T) :
    48^2 ≤ a.majorant / R * (a.gap*T)^2 := by
  rw [a.scale_id hr,le_div_iff₀ hr]
  have h : R ≤ T^2 := by linarith only [ht,le_mul_of_one_le_right (hr.le.trans ht) ht']
  linarith only [h,sq_nonneg (a.A*T)]

theorem absorb_both (hr : 0 < R) (ht : R ≤ T) (ht' : 1 ≤ T)
    (hs : P.bias T * exp (a.slope*a.A*T) ≤ 1) :
    (32*a.moment R*a.length R T^2)^(a.moment R) +
      P.bias T * exp (a.moment R*a.length R T) * (48^2)^(a.moment R) ≤
      2 * (a.majorant/R)^(a.moment R) * (a.gap*T)^(2*a.moment R) := by
  have i := pow_le_pow_left₀ (by positivity) (a.control_variance hr T) (a.moment R)
  have j := pow_le_pow_left₀ (by norm_num) (a.control_mass hr ht ht') (a.moment R)
  have k := mul_le_mul_of_nonneg_right (a.absorption hr ht hs)
    (by positivity : (0 : ℝ) ≤ (48^2)^(a.moment R))
  rw [pow_mul, mul_assoc 2, ← mul_pow]
  rw [two_mul]
  rw [one_mul] at k
  exact add_le_add i (k.trans j)

end Choice
end Twist
