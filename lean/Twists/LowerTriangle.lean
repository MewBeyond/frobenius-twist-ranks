import Twists.PrimeIntegral
import Twists.Weights

open Real Finset MeasureTheory

namespace Twist

variable {u : ℝ}

theorem triangle_lower (hu : 1 ≤ u) :
    u/4-22 ≤ ∑ p ∈ smallPrimes (exp (u/2)), sqWeight u p := by
  have q : 0 < u/2 := by linarith
  have i : IntervalIntegrable (fun x : ℝ => x-22) volume 0 (u/2) :=
    (continuous_id'.sub continuous_const).intervalIntegrable _ _
  have j : IntervalIntegrable (primeStairs u) volume 0 (u/2) :=
    IntervalIntegrable.sum _ (fun p _ => step_integrable q.le p)
  have m := intervalIntegral.integral_mono_on q.le i j (by
    intro x hx
    have s := mertens (one_le_exp_iff.mpr hx.1)
    rwa [log_exp,← stair_value hx.2] at s)
  have a : ∀ x ∈ Set.uIcc 0 (u/2),
      HasDerivAt (fun y : ℝ => y^2/2-22*y) (x-22) x := by
    intro x _
    have b := (((hasDerivAt_id' x).pow 2).div_const 2).sub ((hasDerivAt_id' x).const_mul 22)
    convert b using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt a i,stairs_integral hu] at m
  apply le_of_mul_le_mul_left _ q
  linarith only [m]

lemma tiny_primes (hu : 1 ≤ u) :
    ∑ i ∈ (smallPrimes (exp (u/2))).filter (fun i => ¬5 ≤ i), sqWeight u i ≤ 5 := by
  let s := (smallPrimes (exp (u/2))).filter (fun i => ¬5 ≤ i)
  have h : s ⊆ range 5 := fun _ hi => mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2)
  refine le_trans (b := ∑ _ ∈ s, (1 : ℝ)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    obtain ⟨hp,b⟩ := (mem_smallPrimes (exp_pos _).le).mp (mem_filter.mp hi).1
    have p : (0 : ℝ) < i := by exact_mod_cast hp.pos
    have g := (log_le_iff_le_exp p).mpr b
    have r := (taper_bounds (zero_lt_one.trans_le hu) hp (by linarith only [g])).2
    apply (mul_le_mul_of_nonneg_left r (logPrime hp)).trans
    rw [← mul_div_assoc,mul_one,div_le_one p]
    linarith only [log_le_sub_one_of_pos p]
  rw [sum_const,nsmul_eq_mul,mul_one]
  simpa using (Nat.cast_le (α := ℝ) |>.mpr (card_le_card h))

theorem triangle_primes (hu : 1 ≤ u) :
    u/4-27 ≤ ∑ p ∈ primes (u/2), sqWeight u p := by
  have k := triangle_lower hu
  have g : primes (u/2) = (smallPrimes (exp (u/2))).filter (fun i => 5 ≤ i) := by
    ext
    rw [mem_primes,mem_filter,mem_smallPrimes (exp_pos _).le]
    tauto
  rw [g]
  rw [← sum_filter_add_sum_filter_not _ (fun i => 5 ≤ i)] at k
  linarith only [k,tiny_primes hu]

end Twist
