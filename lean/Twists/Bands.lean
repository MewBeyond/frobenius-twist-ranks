import Twists.Common
import Twists.Mertens

open Finset Real

namespace Twist
namespace Band

noncomputable def indices (L : ℝ) := range (⌊L⌋₊+1)
noncomputable def index (u L : ℝ) (p : ℕ) := ⌊(1 - log p/u)*L⌋₊
noncomputable def part (I : Finset ℕ) (u L : ℝ) (j : ℕ) :=
  I.filter fun p => index u L p = j
noncomputable def top (u L : ℝ) (j : ℕ) := u*(1-j/L)

variable {P : Params} {w : Window} {E : Curve} {u L : ℝ} {N j p : ℕ} {I : Finset ℕ}

lemma mem_indices (hl : 0 ≤ L) : j ∈ indices L ↔ (j : ℝ) ≤ L := by
  rw [indices,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hl]

lemma active (hu : 0 < u) (hl : 0 < L) (hi : I ⊆ good N u) (hp : p ∈ I) :
    index u L p ∈ indices L := by
  apply mem_range.mpr
  refine Nat.lt_succ_iff.mpr (Nat.floor_mono ?_)
  exact mul_le_of_le_one_left hl.le
    (sub_le_self _ (div_nonneg (logPrime (in_good (hi hp))) hu.le))

theorem location (hu : 0 < u) (hl : 0 < L) (hi : I ⊆ good N u)
    (hp : p ∈ part I u L j) :
    top u L j - u/L < log p ∧ log p ≤ top u L j ∧
      1 - log p/u ≤ (j+1 : ℝ)/L := by
  obtain ⟨a,b⟩ := mem_filter.mp hp
  have t := sub_nonneg.mpr ((div_le_one hu).mpr (log_good (hi a)))
  have g := Nat.floor_le (mul_nonneg t hl.le)
  have e := Nat.lt_floor_add_one ((1 - log p/u)*L)
  unfold index at b
  rw [b] at g e
  refine ⟨?_,?_,(le_div_iff₀ hl).mpr e.le⟩
  · unfold top
    field_simp at e ⊢
    linarith only [e]
  · unfold top
    field_simp at g ⊢
    linarith only [g]

lemma shorter (hu : 0 < u) (hl : 0 < L) (hi : I ⊆ good N u) :
    part I u L j ⊆ good N (top u L j) := by
  intro p hp
  obtain ⟨a,b⟩ := mem_filter.mp (hi (mem_filter.mp hp).1)
  obtain ⟨i,r,_⟩ := mem_primes.mp a
  exact mem_filter.mpr ⟨mem_primes.mpr ⟨i,r,(log_le_iff_le_exp
    (by exact_mod_cast i.pos : (0 : ℝ) < p)).mp (location hu hl hi hp).2.1⟩,b⟩

lemma top_nonneg (hu : 0 < u) (hl : 0 < L) (hj : j ∈ indices L) :
    0 ≤ top u L j :=
  mul_nonneg hu.le (sub_nonneg.mpr ((div_le_one hl).mpr ((mem_indices hl.le).mp hj)))

end Band
end Twist
