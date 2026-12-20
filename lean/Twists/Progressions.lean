import Twists.Window

open Real Filter

namespace Twist

variable {Q : ℕ} {T K : ℝ} {P : Params}

/-- The two classical numerical inputs for the cyclotomic field are
the degree and discriminant inequalities. -/
theorem cyclotomic_budget {F : Cell} (hq : 0 < Q) (hf : 0 < F.disc)
    (hd : F.disc ≤ Q^F.degree) (hn : F.degree ≤ Q) (hk : 1 ≤ K)
    (ht : 1 ≤ T) (hu : (Q : ℝ) ≤ K * exp (P.lam*T)) :
    F.cost T ≤ ((2+K+P.lam)*K)*P.scale T := by
  have a : (0 : ℝ) < Q := by exact_mod_cast hq
  have z : (0 : ℝ) < F.disc := by exact_mod_cast hf
  have pk := zero_lt_one.trans_le hk
  have j := log_le_log z (show (F.disc : ℝ) ≤ (Q : ℝ)^F.degree by exact_mod_cast hd)
  rw [log_pow] at j
  have r := log_le_log a hu
  rw [log_mul pk.ne' (exp_pos _).ne',log_exp] at r
  have b : log Q ≤ (K+P.lam)*T := by
    linarith only [r,log_le_sub_one_of_pos pk,le_mul_of_one_le_right pk.le ht]
  have g : (F.degree : ℝ) ≤ Q := by exact_mod_cast hn
  have l : T ≤ exp (P.B*log T) := by
    rw [← log_le_iff_le_exp (zero_lt_one.trans_le ht)]
    exact le_mul_of_one_le_left (log_nonneg ht) (by linarith only [P.hb])
  have i := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq : (1 : ℝ) ≤ Q) ht
  have c : 0 ≤ 2+K+P.lam := by linarith only [P.hl,hk]
  rw [Cell.cost,log_mul (by norm_num) z.ne',Params.scale,exp_add]
  calc
    _ ≤ (2+K+P.lam)*Q*T := by
      linarith only [i,logTwoUpper,j,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg F.degree),
        mul_le_mul_of_nonneg_right g (zero_le_one.trans ht),
        mul_le_mul_of_nonneg_right g (mul_nonneg (add_nonneg pk.le P.hl) (zero_le_one.trans ht))]
    _ ≤ (2+K+P.lam)*(K*exp (P.lam*T))*exp (P.B*log T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu c) l (zero_le_one.trans ht) (by positivity)
    _ = _ := by ring

theorem modulus_smaller (P : Params) (hk : 0 < K) :
    ∀ᶠ T : ℝ in atTop, K*exp (P.lam*T) < exp T := by
  have v : 0 < 1-P.lam := by linarith only [P.ht,P.ht']
  filter_upwards [eventually_gt_atTop (log K / (1-P.lam))] with T ht
  rw [← exp_log hk,← exp_add,exp_lt_exp]
  linarith only [(div_lt_iff₀ v).mp ht]

end Twist
