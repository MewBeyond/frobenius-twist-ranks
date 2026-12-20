import Twists.IntegralBound
import Twists.TrianglePositive

open Real intervalIntegral

namespace Twist
namespace Turan

lemma attains : (∫ t in (-1:ℝ)..1, triangle t) = 1 := by
  rw [paired_integral triangle_test]
  have e : Set.EqOn (fun t => triangle t + triangle (1-t)) (fun _ => 1) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t h
    dsimp [triangle]
    rw [abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr h.2),
      max_eq_left (sub_nonneg.mpr h.2),sub_sub_cancel,max_eq_left h.1]
    ring
  rw [integral_congr e]
  simp

theorem extremal : TestFunction triangle ∧
    ∀ g : ℝ → ℝ, TestFunction g →
      (∫ t in (-1:ℝ)..1, g t) ≤ ∫ t in (-1:ℝ)..1, triangle t := by
  refine ⟨triangle_test,fun _ h => ?_⟩
  rw [attains]
  exact upper h

theorem conductor_term {g : ℝ → ℝ} (h : TestFunction g)
    (hg : 0 < ∫ t in (-1:ℝ)..1, g t) {d ρ : ℝ} (hd : 0 < d) (hr : 0 < ρ) :
    d/ρ + 1/2 ≤ d/(ρ*(∫ t in (-1:ℝ)..1, g t)) + 1/2 :=
  add_le_add_right (div_le_div_of_nonneg_left hd.le (mul_pos hr hg)
    (mul_le_of_le_one_right hr.le (upper h))) _

end Turan
end Twist
