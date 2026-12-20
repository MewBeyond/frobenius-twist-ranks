import Twists.Expansion

open Finset
open scoped symmDiff

namespace Twist

noncomputable def walk (I : Finset ℕ) (b : ℕ → ℝ) :=
  mixedMoment I.powerset I (fun i => |b i|) rad

variable {I J : Finset ℕ} {i : ℕ}

lemma walk_zero (b : ℕ → ℝ) (h : J ⊆ I) :
    walk I b J 0 = if J = ∅ then 1 else 0 := by
  unfold walk
  rw [mixed_zero]
  split
  · subst J; rw [empty_word,avg_const (cube_pos I)]
  · exact cube_cancel h ‹J ≠ ∅›

lemma walk_step (I : Finset ℕ) (b : ℕ → ℝ) (J : Finset ℕ) (j : ℕ) :
    walk I b J (j+1) = ∑ i ∈ I, |b i| * walk I b (J ∆ {i}) j :=
  expand (cube_signs I) _ _ _

theorem cube_majorant (b : ℕ → ℝ) (j : ℕ) (h : J ⊆ I) :
    |mixedMoment I.powerset I b rad J j| ≤ walk I b J j := by
  induction j generalizing J with
  | zero =>
    rw [mixed_zero,walk_zero b h]
    split
    · subst J; rw [empty_word,avg_const (cube_pos I),abs_one]
    · rw [cube_cancel h ‹J ≠ ∅›,abs_zero]
  | succ j ih =>
    rw [expand (cube_signs I),walk_step]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ih (flip_subset hi h)) (abs_nonneg _)

lemma walk_nonneg (b : ℕ → ℝ) (j : ℕ) (h : J ⊆ I) :
    0 ≤ walk I b J j := (abs_nonneg _).trans (cube_majorant b j h)

lemma pair_flip {j : ℕ} (hne : j ≠ i) (hi : i ∉ J) :
    insert i J ∆ {j} = insert i (J ∆ {j}) := by
  ext k
  by_cases e : k = i
  · subst k
    simp [mem_symmDiff,hi,Ne.symm hne]
  · simp [mem_symmDiff,e]

/-- Erasing one occurrence of a distinguished letter leaves at most
j + 1 choices for reinsertion. -/
theorem walk_erase (b : ℕ → ℝ) (hi : i ∈ I) (j : ℕ) (h : J ⊆ I) (h₀ : i ∉ J) :
    walk I b (insert i J) (j+1) ≤ (j+1 : ℝ) * |b i| * walk I b J j := by
  have back : insert i J ∆ {i} = J := by rw [← flip_out h₀, twice]
  induction j generalizing J with
  | zero =>
    rw [walk_step,sum_eq_single_of_mem i hi,back]
    · simp
    · intro l hl hn
      rw [pair_flip hn h₀,walk_zero _ (insert_subset hi (flip_subset hl h))]
      simp
  | succ j ih =>
    rw [walk_step,← add_sum_erase I _ hi,back]
    push_cast
    have bd : (∑ l ∈ I.erase i, |b l| * walk I b (insert i J ∆ {l}) (j+1)) ≤
        ((j:ℝ)+1) * |b i| * walk I b J (j+1) := by
      rw [walk_step I b J j, mul_sum]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i I) ?_)
      · refine sum_le_sum fun l hl => ?_
        obtain ⟨hn,hl'⟩ := mem_erase.mp hl
        rw [pair_flip hn h₀]
        have hm : i ∉ J ∆ {l} := by simp [mem_symmDiff,h₀,Ne.symm hn]
        refine (mul_le_mul_of_nonneg_left
          (ih (flip_subset hl' h) hm (by rw [← flip_out hm,twice])) (abs_nonneg (b l))).trans ?_
        exact le_of_eq (by ring)
      · intro l hl _
        have := walk_nonneg b j (flip_subset hl h)
        positivity
    linarith only [bd]

end Twist
