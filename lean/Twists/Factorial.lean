import Twists.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization

open Real Finset

namespace Twist

theorem factor_log {D : ℕ} (h : D ≠ 0) :
    ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * log p = log D := by
  have e : (∏ p ∈ D.primeFactors, p ^ D.factorization p) = D :=
    Nat.factorization_prod_pow_eq_self h
  have b : (∏ p ∈ D.primeFactors, (p : ℝ) ^ D.factorization p) = D := by
    exact_mod_cast e
  have z := congrArg log b
  rw [Real.log_prod _ _ (by
    intro p hp
    have h' : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
    exact pow_ne_zero _ h')] at z
  simpa only [Real.log_pow] using z

lemma first_power {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    n / p ≤ (n.factorial).factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
  have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr ⟨le_rfl,by omega⟩
  simpa only [pow_one] using
    (single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1)

lemma floor_term {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    n * (log p / p) ≤ (((n.factorial).factorization p : ℝ) * log p) + log p := by
  have h : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by
    exact_mod_cast (Nat.lt_div_mul_add (a := n) hp.pos)
  have g : ((n / p : ℕ) : ℝ) ≤ (n.factorial).factorization p := by
    exact_mod_cast first_power hp n
  have hb : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [← mul_div_assoc, div_le_iff₀ hb]
  have ab : (n : ℝ) ≤ (((n.factorial).factorization p : ℝ) + 1) * p := by
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right ab (logPrime hp)]

theorem prime_over {s : Finset ℕ} {y : ℝ} (hy : 1 ≤ y)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ (p : ℝ) ≤ y) :
    ∑ p ∈ s, log p / p ≤ log y + 3 := by
  let n := ⌊y⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hy
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr (p) (h : p ∈ s) : p ≤ n := Nat.le_floor (hp p h).2
  have hs : s ⊆ n.factorial.primeFactors := by
    intro p h
    exact Nat.mem_primeFactors.mpr ⟨(hp p h).1,
      Nat.dvd_factorial (hp p h).1.pos (hpr p h), Nat.factorial_ne_zero _⟩
  have h₁ : ∑ p ∈ s, (n.factorial.factorization p : ℝ) * log p ≤ log n.factorial := by
    rw [← factor_log (Nat.factorial_ne_zero n)]
    exact sum_le_sum_of_subset_of_nonneg hs fun i hi _ =>
      mul_nonneg (Nat.cast_nonneg _) (logPrime (Nat.mem_primeFactors.mp hi).1)
  have h₂ := chebyshev hn'.le (S := s) (fun p h =>
    ⟨(hp p h).1, by exact_mod_cast hpr p h⟩)
  have h₃ : log n.factorial ≤ (n : ℝ) * log y := by
    rw [← log_pow]
    apply log_le_log (by exact_mod_cast Nat.factorial_pos n)
    refine le_trans (b := (n : ℝ)^n) ?_ ?_
    · exact_mod_cast Nat.factorial_le_pow n
    · exact pow_le_pow_left₀ hn'.le (Nat.floor_le (by linarith)) n
  apply (mul_le_mul_iff_right₀ hn').mp
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, ((n.factorial.factorization p : ℝ) * log p + log p) :=
      sum_le_sum fun p h => floor_term (hp p h).1 n
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [h₁,h₂,h₃]

end Twist
