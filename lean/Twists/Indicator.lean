import Twists.Bumps

open Real Finset

namespace Twist

noncomputable def strip (x t : ℝ) : ℝ := if x < t ∧ t ≤ x+1 then 1 else 0

lemma strip_nonneg (x t : ℝ) : 0 ≤ strip x t := by unfold strip; split <;> norm_num

variable {ψ : ℝ → ℝ} {X h y t : ℝ}

lemma Cut.residual (c : Cut ψ) (hy : 0 < y) (hu : y < 2) (hle : y ≤ h)
    (ht : X < t) :
    |(if t ≤ X+h then (1 : ℝ) else 0) - core ψ X h y t| ≤
      strip X t + strip (X+h-1) t := by
  unfold core
  by_cases e : t ≤ X+h
  · rw [if_pos e,show 1-(1-ψ ((t-X)/y)-ψ ((X+h-t)/y)) =
        ψ ((t-X)/y) + ψ ((X+h-t)/y) by ring,
        abs_of_nonneg (add_nonneg (c.bounds _).1 (c.bounds _).1)]
    apply add_le_add
    · by_cases a : t ≤ X+1
      · rw [strip, if_pos ⟨ht,a⟩]
        exact (c.bounds _).2
      · rw [c.right _ ((le_div_iff₀ hy).mpr (by linarith))]
        apply strip_nonneg
    · by_cases a : X+h-1 < t
      · rw [strip, if_pos ⟨a,by linarith⟩]
        exact (c.bounds _).2
      · rw [c.right _ ((le_div_iff₀ hy).mpr (by linarith))]
        apply strip_nonneg
  · rw [if_neg e, c.right ((t-X)/y) ((le_div_iff₀ hy).mpr (by linarith)),
      c.left _ ((div_le_iff₀ hy).mpr (by linarith)),sub_zero,sub_self,sub_self,abs_zero]
    exact add_nonneg (strip_nonneg _ _) (strip_nonneg _ _)

end Twist
