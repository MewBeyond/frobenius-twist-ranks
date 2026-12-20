import Twists.RateSize

open Real Finset

namespace Twist
namespace Precise

theorem rate_from (P : Params) (q : ℝ → ℝ) {k : ℝ} (hk : 0 < k)
    (h : ∀ w : Window, Window.Admissible P w → noise w ≤ k*q w.T) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve,
    Core P w E → Symmetric P w E → RootLaw w E → Force w E (-1) →
      w.sample.Nonempty ∧
      P.share - C*(q w.T/w.T) ≤ prob w.sample (fun p => E.rank p = 1) := by
  obtain ⟨t,f⟩ := odd_rate P
  have b := half_pos (constant_pos P)
  refine ⟨constant P/2*k,t,mul_pos b hk,?_⟩
  intro w hw E a y r z
  obtain ⟨s,g⟩ := f w hw E a y r z
  refine ⟨s,le_trans (sub_le_sub_left ?_ _) g⟩
  rw [← mul_div_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h w a.data) b.le) a.data.t_pos.le

theorem general_rate (P : Params) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve,
    Core P w E → Symmetric P w E → RootLaw w E → Force w E (-1) →
      w.sample.Nonempty ∧
      P.share - C*√((1+log w.T)/w.T) ≤ prob w.sample (fun p => E.rank p = 1) := by
  obtain ⟨C,t,p,g⟩ := rate_from P loss (k := 3+P.level+P.pivotCap)
    (by linarith only [P.level_one,P.pivot_one]) (fun _ h => general_size h)
  refine ⟨C,t,p,?_⟩
  intro w hw E a y r z
  rw [← time_rate a.data.t_pos]
  exact g w hw E a y r z

theorem low_growth (P : Params) (hk : P.kappa = 0) (hl : P.lam = 0) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve,
    Core P w E → Symmetric P w E → RootLaw w E → Force w E (-1) →
      w.sample.Nonempty ∧
      P.share - C*((1+log w.T)/w.T) ≤ prob w.sample (fun p => E.rank p = 1) :=
  rate_from P (fun t => 1+log t) (smallFactor_pos P) (fun _ h => small_size h hk hl)

end Precise
end Twist
