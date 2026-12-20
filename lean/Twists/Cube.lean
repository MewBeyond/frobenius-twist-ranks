import Twists.Monomial

open Finset
open scoped symmDiff

namespace Twist

noncomputable def rad (i : ℕ) (J : Finset ℕ) : ℝ := if i ∈ J then -1 else 1

lemma cube_signs (I : Finset ℕ) : Signed I.powerset I rad := by
  intro i _ J _
  unfold rad
  split <;> simp

lemma cube_pos (I : Finset ℕ) : I.powerset.Nonempty :=
  ⟨∅,mem_powerset.mpr (empty_subset _)⟩

lemma rad_flip (i : ℕ) (X : Finset ℕ) : rad i (X ∆ {i}) = -rad i X := by
  by_cases h : i ∈ X <;> simp [rad,mem_symmDiff,h]

lemma rad_keep {i j : ℕ} (h : j ≠ i) (X : Finset ℕ) :
    rad j (X ∆ {i}) = rad j X := by simp [rad,mem_symmDiff,h]

lemma word_neg {i : ℕ} {J : Finset ℕ} (hi : i ∈ J) (X : Finset ℕ) :
    word rad J (X ∆ {i}) = -word rad J X := by
  have e : (∏ j ∈ J.erase i, rad j (X ∆ {i})) = ∏ j ∈ J.erase i, rad j X :=
    prod_congr rfl fun _ h => rad_keep (mem_erase.mp h).1 X
  unfold word
  rw [← mul_prod_erase J (fun j => rad j (X ∆ {i})) hi,
    ← mul_prod_erase J (fun j => rad j X) hi,e,rad_flip,neg_mul]

/-- The uniform cube kills exactly the nonempty odd supports. -/
theorem cube_cancel {I J : Finset ℕ} (h : J ⊆ I) (hne : J ≠ ∅) :
    avg I.powerset (word rad J) = 0 := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  have lift (X) (hx : X ∈ I.powerset) : X ∆ {i} ∈ I.powerset :=
    mem_powerset.mpr (flip_subset (h hi) (mem_powerset.mp hx))
  have e : (∑ X ∈ I.powerset, -word rad J X) = ∑ X ∈ I.powerset, word rad J X := by
    exact sum_bij' (fun X _ => X ∆ {i}) (fun X _ => X ∆ {i})
      lift lift (fun X _ => twice X _) (fun X _ => twice X _) (fun X _ => (word_neg hi X).symm)
  rw [sum_neg_distrib] at e
  unfold avg
  rw [show (∑ X ∈ I.powerset, word rad J X) = 0 by linarith,zero_div]

end Twist
