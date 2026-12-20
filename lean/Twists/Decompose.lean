import Twists.Weights

open Real Finset

namespace Twist

variable {P : Params} {w : Window} {E : Curve} {u : ℝ} {p : ℕ}

theorem Local.log_conductor (e : Local w E) (h : Window.Admissible P w)
    (hp : p ∈ w.sample) : log (E.level p) ≤ P.d*w.T + (P.K+2) := by
  have ps := h.good_window p hp
  have pp := (exp_pos w.T).trans ps.2.1
  have lp := log_le_log pp (show (p : ℝ) ≤ 2 * exp w.T by linarith [ps.2.2,h.upper])
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at lp
  have nn : (w.N : ℝ) ≠ 0 := by exact_mod_cast h.conductor.ne'
  rw [e.conductor p hp,Nat.cast_mul,Nat.cast_pow, log_mul nn (by positivity),
    log_pow,Params.d]
  push_cast
  linarith only [lp,logTwoUpper,h.log_level,log_le_sub_one_of_pos P.K_pos]

theorem linear_split (e : Local w E) (h : Window.Admissible P w) (hp : p ∈ w.sample)
    (ut : u ≤ w.T) {D : Finset ℕ} (hd : D ⊆ good w.N u) :
    (∑ i ∈ primes u, E.first i p * edgeWeight u i) =
      score (good w.N u \ D) (coeff E u) signAt p +
      (∑ i ∈ D, E.first i p * edgeWeight u i) +
      (∑ i ∈ bad w.N u, E.first i p * edgeWeight u i) := by
  rw [split_primes w.N,← sum_sdiff hd]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [e.linear h ut hp (mem_sdiff.mp hi).1,coeff]
  ring

theorem square_split (e : Local w E) (h : Window.Admissible P w) (hp : p ∈ w.sample)
    (hu : 1 ≤ u) (ut : u ≤ w.T) :
    (∑ i ∈ primes (u/2), E.second i p * sqWeight u i) =
      -squares w E u + (∑ i ∈ bad w.N (u/2), E.second i p * sqWeight u i) := by
  rw [split_primes w.N,squares, ← sum_neg_distrib]
  apply congrArg (· + _)
  refine sum_congr rfl fun i hi => ?_
  rw [e.quadratic h (by linarith : u/2 ≤ w.T) hp hi]
  ring

end Twist
