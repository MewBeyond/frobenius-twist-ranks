import Twists.Event
import Twists.Detector

open Finset Real

namespace Twist

lemma even_markov {s : Finset ℕ} {P : ℕ → Prop} {x : ℕ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ p ∈ s, P p → t ≤ |x p|) (k : ℕ) :
    prob s P * t^(2*k) ≤ avg s (fun p => x p ^ (2*k)) := by
  rw [prob,← avg_mul]
  apply avg_mono
  intro p hp
  by_cases a : P p
  · rw [flag_yes a,one_mul]
    have q := pow_le_pow_left₀ ht (h p hp a) (2*k)
    rwa [pow_mul (|x p|),sq_abs,← pow_mul] at q
  · rw [flag_no a,zero_mul,pow_mul]
    exact pow_nonneg (sq_nonneg _) _

variable {P : Params} {w : Window} {E : Curve} {u : ℝ} {D : Finset ℕ} {k : ℕ}

theorem detector_moment (h : Window.Admissible P w) (e : Local w E)
    (hs : w.sample.Nonempty) (hu : 1 ≤ u) (ut : u ≤ w.T) (hd : Selected P w u D)
    (hk : (2*(k : ℝ))*u ≤ w.T) :
    avg w.sample (fun p => linearScore w E u D p ^ (2*k)) ≤
      (32*k*u^2)^k + P.bias w.T * exp (k*u) * (48^2)^k := by
  have i := retained_good w u D
  have m := hd.estimates (2*k) (by push_cast; exact hk)
  have b := (P.bias_pos w.T).le
  apply (power_moment hs (h.signed ut i) b (coeff E u) k m).trans
  apply add_le_add
  · have v : 0 ≤ variance (retained w u D) (coeff E u) :=
      sum_nonneg fun _ _ => sq_nonneg _
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (e.variance hu i) (Nat.cast_nonneg (α := ℝ) k)]
  · have a : 0 ≤ mass (retained w u D) (coeff E u) := sum_nonneg fun _ _ => abs_nonneg _
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a (e.mass hu i) (2*k)) b).trans ?_
    rw [mul_pow,← exp_nat_mul,← pow_mul]
    push_cast
    rw [show 2 * (k : ℝ) * (u/2) = k*u by ring]
    exact (by ring : P.bias w.T * (48^(2*k)*exp (k*u)) = _).le

end Twist
