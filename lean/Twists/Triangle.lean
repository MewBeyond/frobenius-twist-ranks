import Twists.Pairs
import Twists.AbelRoot

open Real Finset

namespace Twist

noncomputable def tent (u : ℝ) (i : ℕ) : ℝ := 1 - 2 * log i / u

noncomputable def taper (u : ℝ) (i : ℕ) : ℝ := tent u i / i

variable {s : Finset ℕ} {u : ℝ}

lemma tent_range (hu : 0 < u) {i : ℕ} (hi : Nat.Prime i) (hl : 2 * log i ≤ u) :
    0 ≤ tent u i ∧ tent u i ≤ 1 := by
  unfold tent
  exact ⟨sub_nonneg.mpr ((div_le_one hu).mpr hl),
    sub_le_self _ (div_nonneg (by have := logPrime hi; positivity) hu.le)⟩

lemma taper_bounds (hu : 0 < u) {i : ℕ} (hi : Nat.Prime i) (hl : 2 * log i ≤ u) :
    0 ≤ taper u i ∧ taper u i ≤ 1 / i := by
  obtain ⟨a,b⟩ := tent_range hu hi hl
  exact ⟨div_nonneg a (Nat.cast_nonneg _),div_le_div_of_nonneg_right b (Nat.cast_nonneg _)⟩

lemma taper_order (hu : 0 < u) {i j : ℕ} (h : i ≤ j)
    (hi : Nat.Prime i) (hj : Nat.Prime j) (hl : 2*log j ≤ u) :
    taper u j ≤ taper u i := by
  have pi : 0 < (i : ℝ) := by exact_mod_cast hi.pos
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  refine (div_le_div_of_nonneg_left (tent_range hu hj hl).1 pi hij).trans ?_
  apply div_le_div_of_nonneg_right _ pi.le
  unfold tent
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log pi hij) (by norm_num)) hu.le) 1

/-- The sharp leading constant, valid even if primes are missing. -/
theorem triangle (hu : 1 ≤ u) (hp : ∀ i ∈ s, Nat.Prime i) :
    ∑ i ∈ s, log i * taper u i ≤ u/4 + 12 := by
  let Z := ∑ p ∈ s, log p / p
  let A := ∑ p ∈ s, log p / p * (log p + 3)
  have h : Z^2 ≤ 2*A := prime_tri_step hp
  have hu' : 0 < u := by linarith
  have e : u * (∑ i ∈ s, log i * taper u i) = (u+6)*Z - 2*A := by
    unfold Z A
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i h => ?_
    have hi : (0 : ℝ) < i := by exact_mod_cast (hp i h).pos
    unfold taper tent
    field_simp
    ring
  apply (mul_le_mul_iff_right₀ hu').mp
  rw [e]
  linarith only [sq_nonneg (2*Z - (u+6)), h, hu]

end Twist
