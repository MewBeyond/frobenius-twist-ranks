import Twists.Regime
import Twists.Decay

open Real Filter

namespace Twist
namespace Band

variable {P : Params} {T L : ℝ}

lemma cube_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ x : ℝ in atTop, A*(log x)^3 ≤ x := by
  obtain ⟨u,g⟩ := eventually_atTop.mp
    (log_small (by norm_num : (0:ℝ) ≤ 3) zero_lt_one (log A))
  filter_upwards [eventually_ge_atTop (exp u),eventually_gt_atTop (1:ℝ)] with x hx px
  have q := log_pos px
  have z := zero_lt_one.trans px
  rw [← log_le_log_iff (by positivity) z,log_mul ha.ne' (by positivity),log_pow]
  push_cast
  linarith only [g _ ((le_log_iff_exp_le z).mpr hx)]

lemma small_cost (ht : 0 < T) (hl : 1 ≤ log T) (pl : 0 < L) (h : L ≤ log T)
    (b : 2*P.rough^2*(log T)^3 ≤ T) : P.rough*loss T ≤ T/L := by
  have q := P.rough_pos
  have u := zero_lt_one.trans_le hl
  rw [le_div_iff₀ pl]
  apply le_of_sq_le_sq _ ht.le
  refine (pow_le_pow_left₀ (by unfold loss; positivity)
    (mul_le_mul_of_nonneg_left h (by unfold loss; positivity : 0 ≤ P.rough*loss T)) 2).trans ?_
  rw [mul_pow,mul_pow,loss,sq_sqrt (by positivity)]
  have e := mul_le_mul_of_nonneg_left (by linarith only [hl] : 1+log T ≤ 2*log T)
    (by positivity : 0 ≤ P.rough^2*T*(log T)^2)
  linarith only [e,mul_le_mul_of_nonneg_right b ht.le]

noncomputable def expense (P : Params) := 4*P.fee*P.extra+P.B+1

lemma expense_pos (P : Params) : 0 < expense P := by
  have a := P.fee_pos
  have b := zero_lt_one.trans_le P.extra_one
  unfold expense
  linarith only [P.hb, mul_pos a b]

lemma small_bias (hl : 1 ≤ log T) (pl : 0 < L) (h : L ≤ log T)
    (b : expense P / P.sigma*(log T)^3 ≤ T) :
    P.bias T * exp (P.sigma*(1-1/L)*T) ≤ 1 := by
  have m := expense_pos P
  have u := zero_lt_one.trans_le hl
  have a := P.fee_pos
  have c := zero_lt_one.trans_le P.extra_one
  have e : 0 < 4*P.fee*P.extra := by positivity
  have x : log (4*P.fee*P.extra) + (P.B+1)*log T ≤ expense P*log T := by
    unfold expense
    linarith only [log_le_sub_one_of_pos e,le_mul_of_one_le_right e.le hl]
  have y : expense P*log T*L ≤ P.sigma*T := by
    rw [div_mul_eq_mul_div,div_le_iff₀ P.sigma_pos,mul_comm T] at b
    exact (mul_le_mul_of_nonneg_left h (mul_pos m u).le).trans
      (by linarith only [b,le_mul_of_one_le_right (by positivity : 0 ≤ expense P*(log T)^2) hl])
  unfold Params.bias
  rw [← exp_log e,← exp_add,← exp_add,exp_le_one_iff]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right x pl.le,y]

end Band
end Twist
