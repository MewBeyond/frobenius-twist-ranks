import Twists.Loss

open Real Filter

namespace Twist

theorem log_small {A ε : ℝ} (hA : 0 ≤ A) (he : 0 < ε) (b : ℝ) :
    ∀ᶠ T : ℝ in atTop, A*log T + b ≤ ε*T := by
  filter_upwards [eventually_ge_atTop ((4*A/ε)^2), eventually_ge_atTop (2*b/ε),
    eventually_gt_atTop (0 : ℝ)] with T ha hb ht
  have h := sqrt_le_sqrt ha
  rw [Real.sqrt_sq (by positivity)] at h
  have j := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h) (sqrt_nonneg T)
  rw [mul_right_comm, mul_right_comm (√T), mul_self_sqrt ht.le] at j
  have m := Real.log_le_sub_one_of_pos (sqrt_pos_of_pos ht)
  rw [log_sqrt ht.le] at m
  linarith only [j,mul_le_mul_of_nonneg_left m hA,hA,(div_le_iff₀ he).mp hb]

theorem loss_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, loss T ≤ ε*T := by
  filter_upwards [log_small zero_le_one (pow_pos he 2) 1,
    eventually_ge_atTop (0 : ℝ)] with T ha ht
  rw [one_mul,add_comm] at ha
  calc
    _ ≤ √(T*(ε^2*T)) := sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha ht)
    _ = ε*T := by rw [show T*(ε^2*T) = (ε*T)^2 by ring, Real.sqrt_sq (by positivity)]

theorem scaled_loss_small {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, A*loss T ≤ ε*T := by
  filter_upwards [loss_small (div_pos he hA)] with T ht
  rw [div_mul_eq_mul_div] at ht
  exact (mul_comm A _).le.trans ((le_div_iff₀ hA).mp ht)

namespace Params

variable (P : Params)

theorem shift_small {s : ℝ} (hs : s < P.sigma) :
    ∀ᶠ T : ℝ in atTop, P.bias T * exp (s*T) ≤ 1 := by
  have a := P.fee_pos
  have b := zero_lt_one.trans_le P.extra_one
  have c : 0 < 4 * P.fee * P.extra := by positivity
  filter_upwards [log_small (show 0 ≤ P.B+1 by linarith only [P.hb])
    (sub_pos.mpr hs) (log (4 * P.fee * P.extra))] with T ht
  unfold bias
  rw [← exp_log c,← exp_add,← exp_add,exp_le_one_iff]
  linarith only [ht]

theorem bias_small : ∀ᶠ T : ℝ in atTop, P.bias T ≤ 1 := by
  simpa using P.shift_small P.sigma_pos

end Params

end Twist
