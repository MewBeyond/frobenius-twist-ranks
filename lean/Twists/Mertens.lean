import Twists.LowerFactorial

open Finset Real

namespace Twist

noncomputable def smallPrimes (y : ℝ) := (range (⌊y⌋₊+1)).filter Nat.Prime

lemma mem_smallPrimes {i : ℕ} {y : ℝ} (h : 0 ≤ y) :
    i ∈ smallPrimes y ↔ Nat.Prime i ∧ (i : ℝ) ≤ y := by
  rw [smallPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h,and_comm]

theorem primary_weight {n : ℕ} (hn : 0 < n) :
    log n - 21 ≤ ∑ p ∈ n.factorial.primeFactors, log p / p := by
  let J := n.factorial.primeFactors
  have h (p) (hp : p ∈ J) := (Nat.mem_primeFactors.mp hp).1
  have g := sum_le_sum (s := J) fun p hp => higher_factor (h p hp) n
  unfold J at g
  rw [factor_log (Nat.factorial_ne_zero n),← mul_sum,sum_add_distrib,← mul_sum] at g
  have a : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ a
  have v := mul_le_mul_of_nonneg_left (reciprocal_charge h) a.le
  unfold J at v
  linarith only [g,v,factorial_lower n]

theorem mertens {y : ℝ} (hy : 1 ≤ y) :
    log y - 22 ≤ ∑ p ∈ smallPrimes y, log p / p := by
  let n := ⌊y⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hy
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have py := zero_lt_one.trans_le hy
  have m : y ≤ 2*n := by
    have g : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold n at g ⊢
    linarith only [g,Nat.lt_floor_add_one y]
  have k := log_le_log py m
  rw [log_mul (by norm_num) pn.ne'] at k
  have e : smallPrimes y = n.factorial.primeFactors := by
    ext i
    rw [mem_smallPrimes py.le,Nat.mem_primeFactors]
    by_cases p : Nat.Prime i
    · simp [p,p.dvd_factorial,Nat.factorial_ne_zero,n,Nat.le_floor_iff py.le]
    · simp [p]
  rw [e]
  linarith only [k,logTwoUpper,primary_weight hn]

end Twist
