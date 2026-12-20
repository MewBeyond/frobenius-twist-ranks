import Twists.Decay
import Twists.Detector

open Finset Real Filter

namespace Twist

variable {P : Params} {w : Window} {E : Curve} {u δ : ℝ} {p : ℕ}

/-- The individual bound uses the undeleted alphabet. -/
theorem individual (h : Window.Admissible P w) (e : Local w E)
    (a : Explicit P w E) (hu : 1 ≤ u) (ut : u < w.T) (hp : p ∈ w.sample) :
    E.rank p * u ≤ P.d*w.T + 96*exp (u/2) + u + P.rough*loss w.T := by
  have c : ((∅ : Finset ℕ).card : ℝ) ≤ P.pivotCap*w.T := by
    simpa using mul_nonneg (zero_le_one.trans P.pivot_one) h.t_pos.le
  have b := rank_reduced h e a hu ut (empty_subset _) c hp
  have o := (abs_le.mp (trivial_score h e hu ut.le ∅ hp)).1
  unfold Params.rough
  linarith only [b,o,(abs_le.mp (e.square_abs hu)).2,one_le_loss h.time]

noncomputable def lengthAt (T : ℝ) := 2*log T - 2*log (log T)

lemma length_bounds (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ lengthAt T ∧ lengthAt T ≤ δ*T ∧
      (2-2*δ)*log T ≤ lengthAt T ∧ 96*exp (lengthAt T/2) ≤ δ*T := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (log_small zero_le_one hd 0)
  filter_upwards [eventually_ge_atTop (exp 1),eventually_ge_atTop (exp u),
    eventually_ge_atTop (exp (96/δ)),log_small (by norm_num : (0 : ℝ) ≤ 2) hd 0]
      with T h₁ h₂ h₃ h₄
  have pt := (exp_pos _).trans_le h₁
  have hl : 1 ≤ log T := (le_log_iff_exp_le pt).mpr h₁
  have pl := zero_lt_one.trans_le hl
  have m := hu (log T) ((le_log_iff_exp_le pt).mpr h₂)
  have a : (2-2*δ)*log T ≤ lengthAt T := by unfold lengthAt; linarith only [m]
  refine ⟨?_,?_,a,?_⟩
  · exact (one_le_mul_of_one_le_of_one_le (by linarith only [hd']) hl).trans a
  · unfold lengthAt
    linarith only [log_nonneg hl,h₄]
  · have j := (div_le_iff₀ hd).mp ((le_log_iff_exp_le pt).mpr h₃)
    rw [show lengthAt T/2 = log T - log (log T) by unfold lengthAt; ring,
      exp_sub,exp_log pt,exp_log pl,← mul_div_assoc,div_le_iff₀ pl]
    linarith only [mul_le_mul_of_nonneg_right j pt.le]

end Twist
