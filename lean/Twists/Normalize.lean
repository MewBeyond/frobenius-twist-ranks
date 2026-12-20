import Twists.Orders
import Twists.BandSplit

open Real Finset

namespace Twist
namespace Band
namespace Regime

variable {P : Params} {T R L : ℝ} (r : Regime P T R L) {j : ℕ}

include r

lemma scale_id (j : ℕ) : ratio P R L j * (threshold T L j)^2 =
    2500*(P.d+4)^2 * (j+1 : ℝ)^2 * T^2/(L^3*R) := by
  have l := r.l_pos
  have g := r.r_pos
  unfold ratio base threshold
  field_simp
  ring

lemma control_mass (j : ℕ) : (48:ℝ)^2 ≤
    ratio P R L j * (threshold T L j)^2 := by
  rw [r.scale_id,le_div_iff₀ (mul_pos (pow_pos r.l_pos _) r.r_pos)]
  have a : L^3*R ≤ T^2 := (mul_le_mul_of_nonneg_right r.cube r.r_pos.le).trans
    (by rw [← sq]; exact pow_le_pow_left₀ r.r_pos.le r.rt _)
  have b : 1 ≤ (P.d+4)^2 := one_le_pow₀ (by linarith only [P.d_two])
  have c : 1 ≤ (j+1 : ℝ)^2 := one_le_pow₀ (by simp)
  have m := one_le_mul_of_one_le_of_one_le b c
  refine mul_le_mul ?_ a (mul_pos (pow_pos r.l_pos _) r.r_pos).le ?_
  · linarith only [m]
  · positivity

lemma control_variance (hj : j ∈ indices L) :
    2*(order P R L j:ℝ)*(104*(j+1:ℝ)^2*(width P T R L)^2/L^3) ≤
    ratio P R L j * (threshold T L j)^2 := by
  have l := r.l_pos
  have g := r.r_pos
  have a := pow_le_pow_left₀ (l.le.trans r.enough) r.support_upper 2
  rw [r.scale_id]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (r.order_le hj) (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a
      (by positivity : 0 ≤ 104*(j+1:ℝ)^2)) (pow_pos l 3).le)
    (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith only [show 0 ≤ (j+1:ℝ)^2*(P.d+4)^2*T^2 by positivity]

end Regime
end Band
end Twist
