import Twists.ArticleSample

open Finset

namespace Twist

variable {ι : Type*} {J : Finset ι} {u : ι → Finset ℕ} {f : ℕ → ℝ} {b : ℝ}

lemma sum_of_average (s : Finset ℕ) (f : ℕ → ℝ) :
    (s.card : ℝ) * avg s f = ∑ p ∈ s, f p := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp
  · exact mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr h).ne' : (s.card : ℝ) ≠ 0)

theorem union_average (hd : (J : Set ι).PairwiseDisjoint u) (f : ℕ → ℝ) :
    avg (J.biUnion u) f =
      (∑ j ∈ J, ((u j).card : ℝ) * avg (u j) f) / ∑ j ∈ J, ((u j).card : ℝ) := by
  simp_rw [sum_of_average]
  rw [avg,sum_biUnion hd,card_biUnion hd,Nat.cast_sum]

/-- The common bounds survive unions even when some sign choices have
empty fibres. At least one class must contribute a prime. -/
theorem union_interval {a : ℝ} (hd : (J : Set ι).PairwiseDisjoint u)
    (hs : ∃ j ∈ J, (u j).Nonempty)
    (h : ∀ j ∈ J, (u j).Nonempty → a ≤ avg (u j) f ∧ avg (u j) f ≤ b) :
    a ≤ avg (J.biUnion u) f ∧ avg (J.biUnion u) f ≤ b := by
  have p : 0 < ∑ j ∈ J, ((u j).card : ℝ) := by
    rw [← Nat.cast_sum,← card_biUnion hd]
    exact_mod_cast card_pos.mpr (biUnion_nonempty.mpr hs)
  have m (j : ι) (hj : j ∈ J) :
      (u j).card*a ≤ (u j).card*avg (u j) f ∧ (u j).card*avg (u j) f ≤ (u j).card*b := by
    rcases (u j).eq_empty_or_nonempty with z|v
    · simp [z]
    exact ⟨mul_le_mul_of_nonneg_left (h j hj v).1 (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (h j hj v).2 (Nat.cast_nonneg _)⟩
  rw [union_average hd,le_div_iff₀ p,div_le_iff₀ p,mul_comm a,mul_comm b,sum_mul,sum_mul]
  exact ⟨sum_le_sum fun j hj => (m j hj).1,sum_le_sum fun j hj => (m j hj).2⟩

end Twist
