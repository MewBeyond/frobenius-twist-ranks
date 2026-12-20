import Twists.Transition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Real intervalIntegral

namespace Twist

variable {ψ : ℝ → ℝ} (q : Cut ψ) (h : Continuous ψ)

include q h in
lemma cut_integral {u : ℝ} (hu : 1/2 ≤ u) : (∫ v in (0 : ℝ)..u, ψ v) = 1/4 := by
  have e : (∫ x in (0 : ℝ)..(1/2), ψ x + ψ (1/2-x)) = 1/2 := by
    simp_rw [q.reflect]
    rw [integral_const,smul_eq_mul]
    ring
  have hc : Continuous (fun x => ψ (1/2-x)) := h.comp (continuous_const.sub continuous_id')
  rw [integral_add (h.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),
    integral_comp_sub_left ψ,sub_self,sub_zero] at e
  have z : (∫ v in (1/2 : ℝ)..u, ψ v) = 0 := by
    have u₀ : Set.EqOn ψ (fun _ => 0) (Set.uIcc (1/2) u) := by
      rw [Set.uIcc_of_le hu]
      exact fun v hv => q.right v (by linarith only [hv.1])
    rw [integral_congr u₀,integral_const,smul_zero]
  rw [← integral_add_adjacent_intervals (h.intervalIntegrable _ (1/2))
    (h.intervalIntegrable _ _),z]
  linarith only [e]

include q h in
theorem test_integral {f : ℝ → ℝ} {c : ℝ} (a : Test ψ f c) :
    (∫ v in (0 : ℝ)..1, f v) = c := by
  have hc : Continuous (fun x => ψ (1-x)) := h.comp (continuous_const.sub continuous_id')
  have mc : Continuous (fun x => ψ (2*x)) := h.comp (continuous_const.mul continuous_id')
  have j := cut_integral q h (by norm_num : (1 : ℝ)/2 ≤ 1)
  have g : (∫ v in (0 : ℝ)..1, bump ψ v) = 1/8 := by
    unfold bump
    rw [integral_sub (h.intervalIntegrable _ _)
      (mc.intervalIntegrable _ _),
      integral_comp_mul_left ψ (by norm_num : (2 : ℝ) ≠ 0),smul_eq_mul,
      mul_zero,mul_one,cut_integral q h (by norm_num : (1 : ℝ)/2 ≤ 2),j]
    norm_num
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold middle
    rw [integral_sub ((continuous_const.sub h).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
      integral_sub intervalIntegrable_const (h.intervalIntegrable _ _),
      integral_comp_sub_left ψ,sub_self,sub_zero,integral_const,smul_eq_mul,j]
    norm_num
  · exact g
  · unfold mirror
    rw [integral_comp_sub_left,sub_self,sub_zero,g]

end Twist
