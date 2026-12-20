import Twists.Late

open Finset Real

namespace Twist

noncomputable def Params.symCost (P : Params) := P.K*(P.level+1)^2

lemma Params.sym_nonneg (P : Params) : 0 ≤ P.symCost :=
  mul_nonneg P.K_pos.le (sq_nonneg _)

variable {P : Params} {w : Window} {E : Curve} {u v : ℝ}

lemma Symmetric.control (y : Symmetric P w E) (h : Window.Admissible P w)
    (hv : 2 ≤ v) (hx : v ≤ exp w.T) :
    |symSum w E v| ≤ P.symCost * w.T^2 * √v := by
  have p : 0 < v := by linarith
  have q : 1 ≤ (w.N : ℝ) := by exact_mod_cast h.conductor
  have q₀ : (0 : ℝ) < w.N := by linarith
  have e := log_le_log p hx
  rw [log_exp] at e
  have b : log (2 * w.N * v) ≤ (P.level+1)*w.T := by
    rw [log_mul (by positivity) p.ne']
    linarith only [e,h.log_bad]
  have z : 0 ≤ log (2 * w.N * v) := log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  refine (y v hv).trans ?_
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z b 2)
    (mul_nonneg P.K_pos.le (sqrt_nonneg v))).trans
  unfold Params.symCost
  exact le_of_eq (by ring)

theorem centered_prefix (y : Symmetric P w E) (h : Window.Admissible P w)
    (ht : 2 ≤ w.T) (ut : u ≤ w.T) {i : ℕ} (hi : i ∈ late w u) :
    |prefixSum (late w u) (fun j => U E j * log j) i| ≤ 2*P.symCost * w.T^2 * √i := by
  have le := le_of_not_ge (mem_filter.mp hi).2
  have sl := split_sufficient ht
  have a := (mem_primes.mp (mem_filter.mp (mem_filter.mp hi).1).1).2.2
  have ix : (i : ℝ) ≤ exp w.T := a.trans (exp_le_exp.mpr (by linarith))
  have g := y.control h (by linarith : 2 ≤ splitAt w.T) (le.trans ix)
  have j := g.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt le)
    (mul_nonneg P.sym_nonneg (sq_nonneg w.T)))
  have k := y.control h (by linarith : (2 : ℝ) ≤ i) ix
  rw [late_difference E ht hi]
  exact (abs_sub _ _).trans ((add_le_add k j).trans (by linarith))

theorem centered_tail (y : Symmetric P w E) (h : Window.Admissible P w)
    (ht : 2 ≤ w.T) (hu : 1 ≤ u) (ut : u ≤ w.T) :
    |∑ i ∈ late w u, U E i * sqWeight u i| ≤ 4*P.symCost/w.T^3 := by
  have tp := h.t_pos
  have up := zero_lt_one.trans_le hu
  have hs := P.sym_nonneg
  have lo (i : ℕ) (hi : i ∈ late w u) := (mem_filter.mp (mem_filter.mp hi).1).1
  have hlog (i : ℕ) (hi : i ∈ late w u) : 2*log i ≤ u := by
    linarith only [log_primes (lo i hi)]
  have z := abel_sqrt (s := late w u) (a := fun j => U E j * log j) (b := taper u)
    (K := 2*P.symCost*w.T^2) (y := splitAt w.T) (by positivity)
    (by unfold splitAt; positivity)
    (fun i hi j hj r => taper_order up r (in_primes (lo i hi))
      (in_primes (lo j hj)) (hlog j hj))
    (fun i hi => ⟨le_of_not_ge (mem_filter.mp hi).2,
      taper_bounds up (in_primes (lo i hi)) (hlog i hi)⟩)
    (fun _ hi => centered_prefix y h ht ut hi)
  unfold sqWeight
  simp_rw [← mul_assoc]
  refine z.trans ?_
  rw [splitAt,show w.T^10 = (w.T^5)^2 by ring, sqrt_sq (by positivity)]
  apply le_of_eq
  field_simp
  ring

end Twist
