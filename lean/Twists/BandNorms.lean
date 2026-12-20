import Twists.ShortSum

open Finset Real

namespace Twist
namespace Band

variable {P : Params} {w : Window} {E : Curve} {u L : ℝ} {j p : ℕ} {I : Finset ℕ}

lemma band_coeff (e : Local w E) (hl : 1 ≤ L) (hu : L ≤ u)
    (hi : I ⊆ good w.N u) (hp : p ∈ part I u L j) :
    coeff E u p ^ 2 ≤ 4 * ((j+1 : ℝ)/L)^2 * u * (log p / p) := by
  have g := hi (mem_filter.mp hp).1
  have a := in_good g
  have b : (0 : ℝ) < p := by exact_mod_cast a.pos
  have x := zero_lt_one.trans_le hl
  have t := x.trans_le hu
  have m := logPrime a
  have q := (location t x hi hp).2.2
  have s := (edge_control (hl.trans hu) (mem_filter.mp g).1).1
  have c : |coeff E u p| ≤ 2 * (((j+1 : ℝ)/L) * (log p / √p)) := by
    rw [coeff,abs_mul,abs_of_nonneg s]
    exact mul_le_mul (e.bound g) (mul_le_mul_of_nonneg_right q (by positivity)) s (by norm_num)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) c 2).trans ?_
  rw [mul_pow,mul_pow,div_pow (log p),sq_sqrt b.le]
  calc
    _ ≤ (2:ℝ)^2 * (((j+1 : ℝ)/L)^2 * (u*log p/p)) := by
      have g' : log p ^ 2 ≤ u*log p := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (log_good g) m
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right g' b.le) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem band_variance (e : Local w E) (hl : 1 ≤ L) (hu : L ≤ u)
    (hi : I ⊆ good w.N u) (hj : j ∈ indices L) :
    variance (part I u L j) (coeff E u) ≤ 104 * (j+1 : ℝ)^2 * u^2 / L^3 := by
  have pl := zero_lt_one.trans_le hl
  have pu := pl.trans_le hu
  refine (sum_le_sum fun p hp => band_coeff e hl hu hi hp).trans ?_
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (band_sum pl hu hi hj) (by positivity : 0 ≤
    4 * ((j+1 : ℝ)/L)^2 * u)).trans
  exact le_of_eq (by ring)

theorem band_mass (e : Local w E) (hl : 1 ≤ L) (hu : L ≤ u)
    (hi : I ⊆ good w.N u) (hj : j ∈ indices L) :
    mass (part I u L j) (coeff E u) ≤ 48*exp (top u L j / 2) := by
  have pl := zero_lt_one.trans_le hl
  have pu := pl.trans_le hu
  have g := (primeSums (S := part I u L j)
    (one_le_exp_iff.mpr (top_nonneg pu pl hj)) (fun i hp => by
      have h := shorter pu pl hi hp
      exact ⟨in_good h,(mem_primes.mp (mem_filter.mp h).1).2.2⟩)).2
  refine (sum_le_sum fun _ hp =>
    e.coeff_bound (hl.trans hu) (hi (mem_filter.mp hp).1)).trans ?_
  rw [← mul_sum,exp_half]
  unfold part at g
  linarith only [g]

end Band
end Twist
