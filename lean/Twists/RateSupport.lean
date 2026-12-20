import Twists.Decay

open Real Filter

namespace Twist
namespace Precise

noncomputable def length (P : Params) (T : ℝ) := 2*P.sigma*T - 2*(P.B+3)*log T

lemma available (P : Params) :
    ∀ᶠ T : ℝ in atTop, 2 ≤ T ∧ P.bias T ≤ 1 ∧
      1 ≤ length P T ∧ length P T < T ∧ P.sigma*T ≤ length P T ∧
      P.bias T*exp (length P T / 2) ≤ 1 := by
  have q := P.sigma_pos
  have c := zero_lt_one.trans_le P.extra_one
  have m := P.fee_pos
  have x : 0 < 4 * P.fee * P.extra := by positivity
  have b : 0 < 2*(P.B+3) := by linarith only [P.hb]
  filter_upwards [P.bias_small,eventually_ge_atTop 2,eventually_ge_atTop (1/P.sigma),
    eventually_ge_atTop (4*P.fee*P.extra), log_small b.le q 0] with T hb ht ha hc hd
  have p : 1 < T := by linarith only [ht]
  have t := zero_lt_one.trans p
  have u : P.sigma*T ≤ length P T := by unfold length; linarith only [hd]
  refine ⟨ht,hb,le_trans ?_ u,?_,u,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ q).mp ha
  · unfold length
    linarith only [mul_le_mul_of_nonneg_right P.sigma_half t.le,mul_pos b (log_pos p)]
  · unfold Params.bias length
    rw [← exp_log x,← exp_add,← exp_add,exp_le_one_iff]
    linarith only [log_le_log x hc,log_pos p]

end Precise
end Twist
