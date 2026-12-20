import Twists.Factorial
import Twists.AbelRoot

open Real Finset

namespace Twist

lemma factorial_lower (n : ℕ) : n*log n - n ≤ log n.factorial := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero _),Nat.cast_succ]
    rcases n.eq_zero_or_pos with rfl|m
    · norm_num
    have p : (0 : ℝ) < n := by exact_mod_cast m
    have u := log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/n by positivity)
    rw [log_div (by positivity) p.ne',div_sub_one p.ne',le_div_iff₀ p] at u
    linarith only [h,u]

/-- For any finite set of primes the higher-power correction is bounded. -/
lemma reciprocal_charge {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ p ∈ s, (log p / p) * (1/p) ≤ 10 := by
  have pw (p) (hp : p ∈ s) : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
  have ax (i) (hi : i ∈ s) :
      |prefixSum s (fun p => log p / p) i| ≤ 5*√i := by
    rw [prefixSum,abs_of_nonneg (sum_nonneg (fun p hp =>
      div_nonneg (logPrime (hs p (mem_filter.mp hp).1)) (Nat.cast_nonneg _)))]
    apply (prime_over (pw i hi) (fun p hp =>
      ⟨hs p (mem_filter.mp hp).1,by exact_mod_cast (mem_filter.mp hp).2⟩)).trans
    have g := log_le_sub_one_of_pos (sqrt_pos_of_pos (zero_lt_one.trans_le (pw i hi)))
    rw [log_sqrt (Nat.cast_nonneg i)] at g
    linarith only [g,one_le_sqrt.mpr (pw i hi)]
  have b := abel_sqrt (b := fun p : ℕ => 1/p) (by norm_num : (0 : ℝ) ≤ 5)
    zero_lt_one (fun i hi j _ h => one_div_le_one_div_of_le
      (zero_lt_one.trans_le (pw i hi)) (by exact_mod_cast h))
    (fun i hi => ⟨pw i hi,by positivity,le_rfl⟩) ax
  norm_num at b
  simp only [one_div]
  exact (le_abs_self _).trans b

lemma higher_factor {p : ℕ} (h : p.Prime) (n : ℕ) :
    (n.factorial.factorization p : ℝ) * log p ≤
      n * ((log p / p) + 2 * ((log p / p) * (1/p))) := by
  have e := (Nat.mul_le_mul_right _ (Nat.factorization_factorial_le_div_pred h n)).trans
    (Nat.div_mul_le_self _ _)
  have q : (n.factorial.factorization p : ℝ) * (p-1 : ℝ) ≤ n := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub h.one_lt.le]
    exact_mod_cast e
  have v : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le
  have g : 0 < (p : ℝ) := by linarith
  have b : 1 / ((p : ℝ)-1) ≤ 1/p + 2 * (1/p * (1/p)) := by
    have y : 0 < (p : ℝ)-1 := by linarith
    field_simp
    nlinarith
  have j := (le_div_iff₀ (by linarith : (0:ℝ) < (p:ℝ)-1)).mpr q
  rw [div_eq_mul_one_div _ ((p:ℝ)-1)] at j
  apply (mul_le_mul_of_nonneg_right
    (j.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))) (logPrime h)).trans
  exact le_of_eq (by ring)

end Twist
