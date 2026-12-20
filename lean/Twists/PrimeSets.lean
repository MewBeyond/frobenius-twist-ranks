import Twists.Uniform
import Twists.Triangle

open Finset Real

namespace Twist

noncomputable def primes (u : ℝ) :=
  (range (⌊exp u⌋₊ + 1)).filter fun i => Nat.Prime i ∧ 5 ≤ i

noncomputable def good (N : ℕ) (u : ℝ) := (primes u).filter fun i => ¬i ∣ N
noncomputable def bad (N : ℕ) (u : ℝ) := (primes u).filter fun i => i ∣ N

lemma split_primes (N : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ primes u, f i = (∑ i ∈ good N u, f i) + ∑ i ∈ bad N u, f i := by
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not (primes u) (fun i => i ∣ N) f).symm

variable {u v : ℝ} {i N : ℕ}

lemma mem_primes : i ∈ primes u ↔ Nat.Prime i ∧ 5 ≤ i ∧ (i : ℝ) ≤ exp u := by
  rw [primes,mem_filter,mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (exp_pos _).le]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩, fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

lemma in_primes (hi : i ∈ primes u) : Nat.Prime i := (mem_primes.mp hi).1

lemma log_primes (hi : i ∈ primes u) : log i ≤ u := by
  have hl := log_le_log (by exact_mod_cast (in_primes hi).pos : 0 < (i : ℝ))
    (mem_primes.mp hi).2.2
  rwa [log_exp] at hl

lemma in_good (hi : i ∈ good N u) : Nat.Prime i := in_primes (mem_filter.mp hi).1

lemma log_good (hi : i ∈ good N u) : log i ≤ u := log_primes (mem_filter.mp hi).1

lemma primes_mono (h : u ≤ v) : primes u ⊆ primes v := by
  intro i hi
  obtain ⟨p,m,a⟩ := mem_primes.mp hi
  exact mem_primes.mpr ⟨p,m,a.trans (Real.exp_le_exp.mpr h)⟩

lemma good_mono (N : ℕ) (h : u ≤ v) : good N u ⊆ good N v :=
  filter_subset_filter _ (primes_mono h)

theorem support_size {J : Finset ℕ} (hj : J ⊆ good N u) :
    0 < (∏ i ∈ J, i) ∧ ((∏ i ∈ J, i : ℕ) : ℝ) ≤ exp (J.card * u) := by
  have g := prod_pos (s := J) (f := fun i => i) fun i h => (in_good (hj h)).pos
  refine ⟨g,?_⟩
  rw [← Real.log_le_iff_le_exp (by exact_mod_cast g), Nat.cast_prod,
    Real.log_prod _ _ (by intro i hi; exact_mod_cast (in_good (hj hi)).ne_zero)]
  simpa using (sum_le_sum (s := J) fun i h => log_good (hj h))

end Twist
