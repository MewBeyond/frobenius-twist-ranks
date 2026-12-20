import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Push

open Finset
open scoped symmDiff

namespace Twist

/-- Subspaces in support coordinates, with addition given by exclusive or. -/
structure Binary (P : Finset ℕ) (W : Finset (Finset ℕ)) : Prop where
  zero : ∅ ∈ W
  support : ∀ J ∈ W, J ⊆ P
  add : ∀ J ∈ W, ∀ K ∈ W, J ∆ K ∈ W

lemma twice (J K : Finset ℕ) : J ∆ K ∆ K = J := by
  rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]

variable {P : Finset ℕ} {W : Finset (Finset ℕ)}

def avoid (W : Finset (Finset ℕ)) (i : ℕ) := W.filter fun J => i ∉ J

lemma Binary.restrict (h : Binary P W) (i : ℕ) : Binary (P.erase i) (avoid W i) where
  zero := mem_filter.mpr ⟨h.zero, notMem_empty i⟩
  support := by
    intro J hJ j hj
    obtain ⟨a,b⟩ := mem_filter.mp hJ
    exact mem_erase.mpr ⟨fun e => b (e ▸ hj), h.support J a hj⟩
  add := by
    intro J hJ K hK
    obtain ⟨a,b⟩ := mem_filter.mp hJ
    obtain ⟨c,d⟩ := mem_filter.mp hK
    exact mem_filter.mpr ⟨h.add J a K c, by simp [mem_symmDiff,b,d]⟩

lemma Binary.halve (h : Binary P W) {K : Finset ℕ} (hK : K ∈ W) {i : ℕ} (hi : i ∈ K) :
    (avoid W i).card * 2 = W.card := by
  have e : (W.filter fun J => i ∈ J).card = (avoid W i).card := by
    apply card_bij' (fun J _ => J ∆ K) (fun J _ => J ∆ K)
    · intro J hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨h.add J a K hK, by simp [mem_symmDiff,hi,b]⟩
    · intro J hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨h.add J a K hK, by simp [mem_symmDiff,hi,b]⟩
    · exact fun J _ => twice J K
    · exact fun J _ => twice J K
  have v := filter_card_add_filter_neg_card_eq_card (s := W) (fun J => i ∈ J)
  rw [e] at v
  rw [Nat.mul_two]
  exact v

/-- Exactly one pivot per factor of two. The surviving coordinate subspace
intersects the given subspace only in the zero word. -/
theorem Binary.pivots (h : Binary P W) :
    ∃ D ⊆ P, 2 ^ D.card = W.card ∧
      ∀ J ∈ W, J ⊆ P \ D → J = ∅ := by
  induction P using Finset.strongInductionOn generalizing W with
  | _ P ih =>
    by_cases hn : ∃ J ∈ W, J ≠ ∅
    · obtain ⟨K,hK,hne⟩ := hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
      have hiP := h.support K hK hi
      obtain ⟨D,hD,e,hj⟩ := ih (P.erase i) (erase_ssubset hiP) (h.restrict i)
      have hf : i ∉ D := fun hit => (mem_erase.mp (hD hit)).1 rfl
      refine ⟨insert i D, insert_subset hiP (hD.trans (erase_subset i P)), ?_, ?_⟩
      · rw [card_insert_of_notMem hf, pow_succ, e, h.halve hK hi]
      · intro J hJ hh
        apply hj J (mem_filter.mpr ⟨hJ, fun hit =>
          (mem_sdiff.mp (hh hit)).2 (mem_insert_self _ _)⟩)
        intro j hmem
        obtain ⟨hp,ha⟩ := mem_sdiff.mp (hh hmem)
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => ha (mem_insert.mpr (.inl e)),hp⟩,
          fun hd => ha (mem_insert.mpr (.inr hd))⟩
    · push_neg at hn
      have e : W = {∅} := eq_singleton_iff_unique_mem.mpr ⟨h.zero, hn⟩
      refine ⟨∅, empty_subset _, ?_, fun J hJ _ => hn J hJ⟩
      simp [e]

end Twist
