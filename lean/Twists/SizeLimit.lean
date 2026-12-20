import Twists.LogIntegral
import Twists.Decay

open Filter Real Finset

namespace Twist

lemma Params.bias_vanishes (P : Params) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, P.bias T ≤ ε := by
  have p := half_pos P.sigma_pos
  filter_upwards [P.shift_small (half_lt_self P.sigma_pos),
    eventually_ge_atTop (log (1/ε)/(P.sigma/2))] with T h u
  have g : 1/ε ≤ exp (P.sigma/2*T) := by
    rw [← log_le_iff_le_exp (by positivity),mul_comm]
    exact (div_le_iff₀ p).mp u
  have z := (mul_le_mul_of_nonneg_left g (P.bias_pos T).le).trans h
  rwa [← mul_div_assoc,mul_one,div_le_iff₀ he,one_mul] at z

variable {P : Params} {w : Window} {ε : ℝ}

lemma upper_logs (h : Window.Admissible P w) :
    logCount w.sample (exp w.T + w.H) ≤ w.sample.card * (w.T+1) := by
  rw [logCount,filter_eq_self.mpr (fun i hi => (h.good_window i hi).2.2)]
  apply le_trans _ (show (∑ _ ∈ w.sample, (w.T+1)) = w.sample.card * (w.T+1) by rw [sum_const,nsmul_eq_mul]).le
  refine sum_le_sum fun p hp => ?_
  have g := h.good_window p hp
  have a := log_le_log ((exp_pos w.T).trans g.2.1)
    (show (p : ℝ) ≤ 2 * exp w.T by linarith only [h.upper,g.2.2])
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at a
  linarith only [a,logTwoUpper]

theorem size_ratio (h : Window.Admissible P w) (r : Window.Chebotarev P w)
    (he : 0 < ε) (hb : P.bias w.T ≤ 1) (hc : P.bias w.T ≤ ε) (ht : 4/ε ≤ w.T) :
    |w.sample.card * w.T / (w.chosen.density * w.H) - 1| ≤ ε := by
  have u := (h.size r hb).upper
  have q := h.selected.density_pos
  have m := mul_pos q h.h_pos
  have e := (div_le_iff₀ h.h_pos).mp (h.relative.trans hc)
  have a := mul_le_mul_of_nonneg_left e q.le
  have b := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp ht)
    (Nat.cast_nonneg (α := ℝ) w.sample.card)
  have z := mul_le_mul_of_nonneg_right u he.le
  have g := abs_le.mp (h.count r w.H h.h_pos.le le_rfl)
  have l := (h.good_window.total h.time h.upper).1
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ m,div_le_iff₀ m]
  constructor <;> linarith only [a,b,z,g,l,upper_logs h,mul_pos he m]

theorem sample_asymptotic (P : Params) (he : 0 < ε) :
    ∃ t : ℝ, ∀ w : Window, t ≤ w.T → Window.Admissible P w → Window.Chebotarev P w →
      w.sample.Nonempty ∧
      |w.sample.card*w.T/(w.chosen.density*w.H) - 1| ≤ ε := by
  obtain ⟨t,g⟩ := eventually_atTop.mp (P.bias_small.and
    ((P.bias_vanishes he).and (eventually_ge_atTop (4/ε))))
  refine ⟨t,?_⟩
  intro w hw h r
  obtain ⟨a,b,c⟩ := g w.T hw
  exact ⟨(h.size r a).pos,size_ratio h r he a b c⟩

end Twist
