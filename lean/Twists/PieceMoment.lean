import Twists.BandNorms
import Twists.Markov

open Finset Real

namespace Twist
namespace Band

variable {P : Params} {w : Window} {E : Curve} {u L : ℝ}
  {D : Finset ℕ} {j k : ℕ}

noncomputable def piece (w : Window) (E : Curve) (u L : ℝ) (D : Finset ℕ) (j : ℕ) :=
  score (part (retained w u D) u L j) (coeff E u) signAt

/-- The order can depend on the band. At every order the common
choice of deleted coordinates is used. -/
theorem local_moment (h : Core P w E) (hs : w.sample.Nonempty)
    (hl : 1 ≤ L) (hu : L ≤ u) (ut : u ≤ w.T) (hd : Common P w u D)
    (hj : j ∈ indices L) (hk : (2*(k : ℝ))*top u L j ≤ w.T)
    (hf : P.bias w.T * exp (k*top u L j) ≤ 1) :
    avg w.sample (fun p => piece w E u L D j p ^ (2*k)) ≤
      (2*k*(104*(j+1 : ℝ)^2*u^2/L^3))^k + (48^2)^k := by
  let J := part (retained w u D) u L j
  have pl := zero_lt_one.trans_le hl
  have pu := pl.trans_le hu
  have i := retained_good w u D
  have a : J ⊆ retained w u D := filter_subset _ _
  have m := hd J a (top u L j) (top_nonneg pu pl hj)
    (shorter pu pl i) (2*k) (by push_cast; exact hk)
  have b := (P.bias_pos w.T).le
  apply (power_moment hs (h.data.signed ut (a.trans i)) b (coeff E u) k m).trans
  apply add_le_add
  · have z : 0 ≤ variance J (coeff E u) := sum_nonneg fun _ _ => sq_nonneg _
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (band_variance h.localData hl hu i hj) (by positivity)) _
  · have z : 0 ≤ mass J (coeff E u) := sum_nonneg fun _ _ => abs_nonneg _
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z
      (band_mass h.localData hl hu i hj) (2*k)) b).trans ?_
    rw [mul_pow,← exp_nat_mul,← pow_mul]
    push_cast
    rw [show 2*(k : ℝ)*(top u L j/2) = k*top u L j by ring,← mul_assoc,
      mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) hf

end Band
end Twist
