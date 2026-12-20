import Twists.Half

open Finset Real

namespace Twist

theorem singleton_estimate {s I : Finset ℕ} {x : ℕ → ℕ → ℝ} {β : ℝ}
    (h : Mixed s I x 1 β) (b : ℕ → ℝ) : |avg s (score I b x)| ≤ β*mass I b := by
  unfold score
  rw [avg_sum,mass,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have e : |avg s (x i)| ≤ β := by
    have m := h {i} (singleton_subset_iff.mpr hi) (singleton_ne_empty _) (by simp)
    rwa [show word x {i} = x i by funext p; simp [word]] at m
  rw [avg_scale,abs_mul,mul_comm β]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

noncomputable def rankMean (w : Window) (E : Curve) :=
  avg w.sample fun p => (E.rank p : ℝ)

variable {P : Params} {w : Window} {E : Curve} {u : ℝ}

lemma average_detector (e : Local w E)
    (hs : w.sample.Nonempty) (hu : 1 ≤ u) (ut : u < w.T) {D : Finset ℕ}
    (hd : Selected P w u D) (hb : P.bias w.T * exp (u/2) ≤ 1)
    {A : ℝ} (hA : ∀ p ∈ w.sample, E.rank p * u ≤ P.d*w.T -
      2*linearScore w E u D p + u/2 + A) :
    rankMean w E * u ≤ P.d*w.T + u/2 + A + 96 := by
  have b := hd.estimates 1 (by simpa using ut.le)
  have m : |avg w.sample (linearScore w E u D)| ≤ 48 := by
    apply (singleton_estimate b (coeff E u)).trans
    have g := e.mass hu (retained_good w u D)
    have z := mul_le_mul_of_nonneg_left g (P.bias_pos w.T).le
    unfold retained at z
    linarith only [z,hb]
  have j := avg_mono (s := w.sample) (f := fun p => E.rank p * u)
    (g := fun p => P.d*w.T - 2*linearScore w E u D p + u/2 + A)
    hA
  rw [avg_mul, avg_add, avg_add,avg_sub,avg_scale w.sample (linearScore w E u D) 2,avg_const hs,avg_const hs,avg_const hs] at j
  unfold rankMean
  linarith only [j,(abs_le.mp m).1]

theorem mean_detector (h : Window.Admissible P w) (e : Local w E) (a : Explicit P w E)
    (y : Symmetric P w E) (hs : w.sample.Nonempty)
    (ht : 2 ≤ w.T) (hu : 1 ≤ u) (ut : u < w.T) {D : Finset ℕ}
    (hd : Selected P w u D) (hb : P.bias w.T * exp (u/2) ≤ 1) :
    rankMean w E * u ≤ P.d*w.T + u/2 + P.fine*loss w.T + 96 := by
  exact average_detector e hs hu ut hd hb fun _ hp => fine_rank h e a y ht hu ut hd hp

end Twist
