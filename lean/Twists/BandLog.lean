import Twists.Orders

open Finset Real

namespace Twist
namespace Band

noncomputable def charge (P : Params) :=
  P.exponent * (2*log (base P) + 12*log 12 + 8) + 2

lemma log_index (j : ℕ) : 12*log (j+1 : ℝ) ≤ j + 12*log 12 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < (j+1 : ℝ)/12)
  rw [log_div (by positivity) (by norm_num)] at h
  linarith only [h]

namespace Regime

variable {P : Params} {T R L : ℝ} (r : Regime P T R L) {j : ℕ}

include r

lemma order_floor (j : ℕ) :
    P.exponent*R*(L+(j : ℝ)-4) - L ≤ (order P R L j : ℝ)*L := by
  have e := mul_le_mul_of_nonneg_right
    (Nat.lt_floor_add_one (P.exponent*R*(1+((j : ℝ)-4)/L))).le r.l_pos.le
  unfold order
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ r.l_pos.ne'] at e
  linarith only [e]

lemma log_floor (j : ℕ) :
    P.exponent*R*(log L-4) - L ≤ (order P R L j : ℝ)*log L := by
  have p := mul_pos P.exponent_pos r.r_pos
  rcases le_total ((order P R L j : ℝ)) (P.exponent*R) with h|h
  · have q := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos r.l_pos) (sub_nonneg.mpr h)
    linarith only [r.order_floor j,q,h,
      mul_nonneg p.le (Nat.cast_nonneg (α := ℝ) j)]
  · linarith only [mul_le_mul_of_nonneg_right h (log_nonneg r.l_one.le),p,r.l_pos]

lemma log_cost (hj : j ∈ indices L) :
    (order P R L j : ℝ) * (log (base P) + 6 * log (j+1 : ℝ)) ≤
    P.exponent*R*(2*log (base P) + (j : ℝ) + 12*log 12) := by
  have q := log_nonneg (base_one P)
  have g := log_nonneg (by simp : 1 ≤ (j+1 : ℝ))
  apply (mul_le_mul_of_nonneg_right (r.twice_order hj) (by positivity :
    0 ≤ log (base P) + 6 * log (j+1 : ℝ))).trans
  linarith only [mul_le_mul_of_nonneg_left (log_index j) (mul_pos P.exponent_pos r.r_pos).le]

theorem power_price (hj : j ∈ indices L) :
    ratio P R L j ^ order P R L j ≤
      exp (charge P*R - P.exponent*R*(L+log L)) := by
  have b := zero_lt_one.trans_le (base_one P)
  have p := r.r_pos
  have l := r.l_pos
  unfold ratio charge
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_div (by positivity) (by positivity),
    log_mul b.ne' (by positivity), log_pow, log_mul p.ne' l.ne', r.logs]
  push_cast
  linarith only [r.log_cost hj,r.order_floor j,r.log_floor j,r.l_le]

end Regime
end Band
end Twist
