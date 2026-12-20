import Twists.Curve

open Finset Real

namespace Twist

noncomputable def splitAt (T : ℝ) := T^10

noncomputable def early (w : Window) (u : ℝ) :=
  (good w.N (u/2)).filter fun i : ℕ => (i : ℝ) ≤ splitAt w.T

noncomputable def late (w : Window) (u : ℝ) :=
  (good w.N (u/2)).filter fun i : ℕ => ¬(i : ℝ) ≤ splitAt w.T

lemma all_good {i N : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    i ∈ allGood N v ↔ Nat.Prime i ∧ ¬i ∣ N ∧ (i : ℝ) ≤ v := by
  rw [allGood,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hv]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩, fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

lemma all_good_subset {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (N : ℕ) :
    allGood N a ⊆ allGood N b := by
  intro i hi
  obtain ⟨p,x,r⟩ := (all_good ha).mp hi
  exact (all_good (ha.trans h)).mpr ⟨p,x,r.trans h⟩

variable {w : Window} {u : ℝ} {i : ℕ}

lemma split_sufficient {T : ℝ} (ht : 2 ≤ T) : 5 ≤ splitAt T := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht 10
  unfold splitAt
  norm_num at h
  linarith

lemma late_indices (ht : 2 ≤ w.T) (hi : i ∈ late w u) :
    (late w u).filter (fun j => j ≤ i) =
      allGood w.N i \ allGood w.N (splitAt w.T) := by
  have sy := split_sufficient ht
  have hy : 0 ≤ splitAt w.T := by linarith
  have hil := (mem_primes.mp (mem_filter.mp (mem_filter.mp hi).1).1).2.2
  ext j
  rw [mem_filter,mem_sdiff,all_good (Nat.cast_nonneg _),all_good hy,late,mem_filter,
    good,mem_filter,mem_primes]
  constructor
  · rintro ⟨⟨⟨⟨p,_,_⟩,b⟩,z⟩,r⟩
    exact ⟨⟨p,b,by exact_mod_cast r⟩, fun e => z e.2.2⟩
  · rintro ⟨⟨p,b,r⟩,z⟩
    have v : ¬(j : ℝ) ≤ splitAt w.T := fun e => z ⟨p,b,e⟩
    have l : (5 : ℝ) ≤ j := sy.trans (le_of_not_ge v)
    exact ⟨⟨⟨⟨p,by exact_mod_cast l,r.trans hil⟩,b⟩,v⟩,by exact_mod_cast r⟩

theorem late_difference (E : Curve) (ht : 2 ≤ w.T) (hi : i ∈ late w u) :
    prefixSum (late w u) (fun j => U E j * log j) i =
      symSum w E i - symSum w E (splitAt w.T) := by
  have h := (split_sufficient ht)
  have g := all_good_subset (by linarith : 0 ≤ splitAt w.T)
    (le_of_not_ge (mem_filter.mp hi).2) w.N
  rw [prefixSum,late_indices ht hi,symSum,symSum]
  exact eq_sub_of_add_eq (sum_sdiff g)

end Twist
