import Twists.Trace
import Twists.EvenMoment

open Finset Real

namespace Twist

variable {w : Window} {E : Curve} {i : ℕ} {u : ℝ} {I : Finset ℕ}

lemma edge_control (hu : 1 ≤ u) (hi : i ∈ primes u) :
    0 ≤ edgeWeight u i ∧ edgeWeight u i ≤ log i / √i := by
  have p := in_primes hi
  have h : 0 ≤ log i / √i := div_nonneg (logPrime p) (sqrt_nonneg _)
  have t := zero_lt_one.trans_le hu
  exact ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one t).mpr (log_primes hi))) h,
    mul_le_of_le_one_left h (sub_le_self _ (div_nonneg (logPrime p) t.le))⟩

lemma sq_control (hu : 1 ≤ u) (hi : i ∈ primes (u/2)) :
    0 ≤ sqWeight u i ∧ sqWeight u i ≤ log i / √i := by
  have p := in_primes hi
  have l := logPrime p
  have a := taper_bounds (zero_lt_one.trans_le hu) p
    (show 2*log i ≤ u by linarith only [log_primes hi])
  have c : (1 : ℝ) ≤ i := by exact_mod_cast p.one_lt.le
  have b : √(i : ℝ) ≤ i := by
    have z := sqrt_le_sqrt (le_mul_of_one_le_left (zero_le_one.trans c) c)
    rwa [sqrt_mul_self (zero_le_one.trans c)] at z
  refine ⟨mul_nonneg l a.1,(mul_le_mul_of_nonneg_left a.2 l).trans ?_⟩
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left l (sqrt_pos_of_pos (zero_lt_one.trans_le c)) b

lemma Local.coeff_bound (a : Local w E) (hu : 1 ≤ u) (hi : i ∈ good w.N u) :
    |coeff E u i| ≤ 2 * (log i / √i) := by
  obtain ⟨l,r⟩ := edge_control hu (mem_filter.mp hi).1
  rw [coeff,abs_mul,abs_of_nonneg l]
  exact mul_le_mul (a.bound hi) r l (by norm_num)

lemma Local.mass (a : Local w E) (hu : 1 ≤ u) (hi : I ⊆ good w.N u) :
    Twist.mass I (coeff E u) ≤ 48 * exp (u/2) := by
  have g := (primeSums (S := I) (Real.one_le_exp_iff.mpr (zero_le_one.trans hu))
    (fun i h => ⟨in_good (hi h),(mem_primes.mp (mem_filter.mp (hi h)).1).2.2⟩)).2
  refine (sum_le_sum (s := I) fun i h => a.coeff_bound hu (hi h)).trans ?_
  rw [← mul_sum, exp_half]
  linarith only [g]

lemma Local.coeff_sq (a : Local w E) (hu : 1 ≤ u) (hi : i ∈ good w.N u) :
    coeff E u i ^ 2 ≤ (4*u)*(log i / i) := by
  have p := in_good hi
  have h := a.coeff_bound hu hi
  have v : 0 < (i : ℝ) := by exact_mod_cast p.pos
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [mul_pow,div_pow,sq_sqrt v.le,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_right (log_good hi) (logPrime p)]) v.le

lemma Local.variance (a : Local w E) (hu : 1 ≤ u) (hi : I ⊆ good w.N u) :
    Twist.variance I (coeff E u) ≤ 16*u^2 := by
  have g := prime_over (s := I) (Real.one_le_exp_iff.mpr (zero_le_one.trans hu))
    (fun _ h => ⟨in_good (hi h),(mem_primes.mp (mem_filter.mp (hi h)).1).2.2⟩)
  rw [Real.log_exp] at g
  refine (sum_le_sum (s := I) fun _ h => a.coeff_sq hu (hi h)).trans ?_
  rw [← mul_sum]
  nlinarith only [hu,mul_le_mul_of_nonneg_left g (zero_le_one.trans hu)]

end Twist
