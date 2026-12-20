import Twists.Support

open Real Filter

namespace Twist

noncomputable def decay (b R : ℝ) := exp (-b*(R*log R))

variable {P : Params} {b R : ℝ}

theorem Choice.power_estimate (a : Choice P b) :
    ∀ᶠ R : ℝ in atTop, (a.majorant/R)^(a.moment R) ≤ decay b R := by
  obtain ⟨s,hs,hq⟩ := exists_between a.margin
  filter_upwards [eventually_ge_atTop a.majorant,
    eventually_ge_atTop (exp (s*log a.majorant/(s-b))), a.growing_order hq]
    with R hm he hk
  have hr := a.majorant_pos.trans_le hm
  have l := (div_le_iff₀ (sub_pos.mpr hs)).mp ((le_log_iff_exp_le hr).mpr he)
  have j := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (log_le_log a.majorant_pos hm))
  unfold decay
  rw [← log_le_iff_le_exp (pow_pos (div_pos a.majorant_pos hr) _),
    log_pow,log_div a.majorant_pos.ne' hr.ne']
  linarith only [j,mul_le_mul_of_nonneg_right l hr.le]

lemma bounded_decay (hb : 0 < b) (hr : 0 ≤ R) {U : ℝ} (hu : R ≤ U) :
    1 ≤ exp (b*U^2) * decay b R := by
  unfold decay
  rw [← exp_add,one_le_exp_iff]
  have a : log R ≤ R := by
    rcases hr.eq_or_lt with e|e
    · simp [← e]
    · linarith only [log_le_sub_one_of_pos e]
  have v : R*log R ≤ U^2 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left a hr).trans (mul_self_le_mul_self hr hu)
  linarith only [mul_le_mul_of_nonneg_left v hb.le]

lemma decay_mono {c : ℝ} (h : c ≤ b) (hr : 1 ≤ R) : decay b R ≤ decay c R :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h)
    (mul_nonneg (zero_le_one.trans hr) (log_nonneg hr)))

end Twist
