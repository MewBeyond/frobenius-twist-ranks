import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Real Finset

namespace Twist
namespace Turan

/-- Real positive definiteness with arbitrary finite lists and real coefficients. -/
def Positive (g : ℝ → ℝ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (x a : ι → ℝ),
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * g (x i - x j)

structure TestFunction (g : ℝ → ℝ) : Prop where
  regular : Continuous g
  symmetric : ∀ x, g (-x) = g x
  at_zero : g 0 = 1
  edge : ∀ x, 1 ≤ |x| → g x = 0
  positive : Positive g

variable {g : ℝ → ℝ} (h : TestFunction g) {x : ℝ}

include h

lemma off_diagonal (hx : x ∈ Set.Icc (0:ℝ) 1) (i j : ℕ) :
    g (x+i-j) = (if i = j then g x else 0) +
      (if i+1 = j then g (1-x) else 0) := by
  rcases hx with ⟨l,u⟩
  by_cases a : i = j
  · subst j
    simp
  by_cases b : i+1 = j
  · subst j
    rw [if_neg a,if_pos rfl,zero_add,Nat.cast_add,Nat.cast_one,
      show x+i-(i+1:ℝ) = -(1-x) by ring,h.symmetric]
  rw [if_neg a,if_neg b,add_zero]
  apply h.edge
  rcases lt_or_gt_of_ne a with c|c
  · have d : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
    linarith only [d,u,neg_le_abs (x+i-j)]
  · have d : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith only [d,l,le_abs_self (x+i-j)]

lemma cross (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (m+1), g (x+i-j)) =
      (m+1 : ℝ)*g x + m*g (1-x) := by
  have e (i : ℕ) (hi : i ∈ range (m+1)) :
      ∑ j ∈ range (m+1), g (x+i-j) = g x + (if i < m then g (1-x) else 0) := by
    simp_rw [off_diagonal h hx,sum_add_distrib,sum_ite_eq]
    rw [if_pos hi]
    simp
  rw [sum_congr rfl e,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_succ,sum_range_succ]
  simp [sum_congr rfl (s₁ := range m) (g := fun _ => g (1-x))
    (fun i hi => if_pos (mem_range.mp hi))]

lemma same_row (m : ℕ) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (m+1), g ((i:ℝ)-j)) = m+1 := by
  simpa [h.at_zero,h.edge 1 (by norm_num)] using
    cross h (x := 0) ⟨le_rfl,zero_le_one⟩ m

end Turan
end Twist
