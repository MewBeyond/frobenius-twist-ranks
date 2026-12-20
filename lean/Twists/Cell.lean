import Twists.Sharp

open Finset Real

namespace Twist

/-- One conjugacy class and its primes in the window, before excluding
divisors of 2N. The integer size is the cardinality of the class. -/
structure Cell where
  degree : ℕ
  disc : ℕ
  size : ℕ
  primes : Finset ℕ

noncomputable def Cell.density (F : Cell) : ℝ := (F.size : ℝ) / F.degree

noncomputable def Cell.cost (F : Cell) (T : ℝ) : ℝ :=
  log (2 * (F.disc : ℝ)) + F.degree * T

def clean (N : ℕ) (s : Finset ℕ) : Finset ℕ := s.filter fun p => ¬p ∣ 2*N

def Cell.sample (F : Cell) (N : ℕ) : Finset ℕ := clean N F.primes

structure Regular (F : Cell) (T H : ℝ) : Prop where
  positive : 0 < F.degree
  discriminant : 0 < F.disc
  nonempty : 0 < F.size
  upper : F.size ≤ F.degree
  primes : InWindow F.primes (exp T) H

/-- R, Corollary A.1. This is the normalized smooth count on subintervals
of the fixed window for the three tests and one common constant. -/
def SmoothR (F : Cell) (ψ : ℝ → ℝ) (T H K : ℝ) : Prop :=
  ∀ f c, Test ψ f c → ∀ x y, 2 ≤ x → exp T ≤ x → 0 < y → y ≤ x →
    x+y ≤ exp T+H →
    |weighted F.primes f x y / F.density - y*c| ≤
      K * √x * (log (2 * (F.disc : ℝ)) + F.degree * log (x/y))

variable {F : Cell} {T H : ℝ}

lemma Regular.sample (r : Regular F T H) (N : ℕ) : InWindow (F.sample N) (exp T) H :=
  r.primes.sub (filter_subset _ _)

lemma Regular.density_pos (r : Regular F T H) : 0 < F.density :=
  div_pos (by exact_mod_cast r.nonempty) (by exact_mod_cast r.positive)

lemma Regular.density_le (r : Regular F T H) : F.density ≤ 1 :=
  (div_le_one (by exact_mod_cast r.positive : (0 : ℝ) < F.degree)).mpr
    (by exact_mod_cast r.upper)

lemma Regular.thin (r : Regular F T H) : 1 ≤ F.density * F.degree := by
  unfold Cell.density
  rw [div_mul_cancel₀ _ (by exact_mod_cast r.positive.ne')]
  exact_mod_cast r.nonempty

lemma Regular.log_disc (r : Regular F T H) : 0 ≤ log (2 * (F.disc : ℝ)) := by
  have h : (1 : ℝ) ≤ F.disc := by exact_mod_cast r.discriminant
  exact log_nonneg (by linarith)

lemma Regular.degree_le (r : Regular F T H) : (F.degree : ℝ)*T ≤ F.cost T :=
  le_add_of_nonneg_left r.log_disc

lemma Regular.time_le (r : Regular F T H) (hT : 0 ≤ T) : T ≤ F.cost T := by
  have h : (1 : ℝ) ≤ F.degree := by exact_mod_cast r.positive
  exact (le_mul_of_one_le_left hT h).trans r.degree_le

lemma Regular.scaled (r : Regular F T H) (hT : 0 ≤ T) : T ≤ F.density * F.cost T := by
  have h := le_mul_of_one_le_left hT r.thin
  rw [mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left r.degree_le r.density_pos.le)

lemma logCount_clean {s : Finset ℕ} {X : ℝ} (hs : InWindow s X H)
    {N : ℕ} (hn : 0 < N) (v : ℝ) :
    |logCount s v - logCount (clean N s) v| ≤ log (2 * (N : ℝ)) := by
  unfold logCount clean
  have eq : (s.filter fun p => ¬ p ∣ 2*N).filter (fun p : ℕ => (p : ℝ) ≤ v) =
      (s.filter fun p : ℕ => (p : ℝ) ≤ v).filter fun p => ¬ p ∣ 2*N := by
    ext p
    simp only [mem_filter, and_assoc,and_comm,and_left_comm]
  rw [eq, ← sum_filter_add_sum_filter_not (s.filter fun p : ℕ => (p : ℝ) ≤ v)
      (fun p => p ∣ 2*N), add_sub_cancel_right]
  rw [abs_of_nonneg (sum_nonneg fun i hi => logPrime
    (hs i (mem_filter.mp (mem_filter.mp hi).1).1).1)]
  have h := primeLeLog (S := (s.filter fun p : ℕ => (p : ℝ) ≤ v).filter fun p => p ∣ 2*N)
    (fun i hi => (hs i (mem_filter.mp (mem_filter.mp hi).1).1).1)
    (by positivity : 0 < 2*N) (prod_primes_dvd _
      (fun i hi => (hs i (mem_filter.mp (mem_filter.mp hi).1).1).1.prime)
      (fun _ hi => (mem_filter.mp hi).2))
  simpa using h

end Twist
