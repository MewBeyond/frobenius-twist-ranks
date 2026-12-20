import Twists.Weights
import Twists.Loss
import Twists.Select

open Finset Real

namespace Twist

lemma weight_charge {s : Finset ℕ} {a b : ℕ → ℝ} {z : ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ 2)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ log i / √i)
    (h : ∑ i ∈ s, log i / √i ≤ z) :
    |∑ i ∈ s, a i * b i| ≤ 2*z := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (hb i hi).1]
  exact mul_le_mul (ha i hi) (hb i hi).2 (hb i hi).1 (by norm_num)

variable {P : Params} {w : Window} {E : Curve} {u : ℝ} {D : Finset ℕ} {p : ℕ}

def BadCost (N : ℕ) (A : ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ i ∈ s, Nat.Prime i ∧ i ∣ N) → ∑ i ∈ s, log i / √i ≤ A

lemma Local.bad_linear (e : Local w E) {A : ℝ} (g : BadCost w.N A)
    (hp : p ∈ w.sample) (hu : 1 ≤ u) :
    |∑ i ∈ Twist.bad w.N u, E.first i p * edgeWeight u i| ≤
      2 * A := by
  refine weight_charge (a := fun i => E.first i p) ?_
    (fun i hi => edge_control hu (mem_filter.mp hi).1)
    (g _ (fun i hi =>
      ⟨in_primes (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩))
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact (e.bad p hp i (in_primes a) (mem_primes.mp a).2.1 b).1

lemma Local.bad_square (e : Local w E) {A : ℝ} (g : BadCost w.N A)
    (hp : p ∈ w.sample) (hu : 1 ≤ u) :
    |∑ i ∈ Twist.bad w.N (u/2), E.second i p * sqWeight u i| ≤
      2 * A := by
  refine weight_charge (a := fun i => E.second i p) ?_
    (fun i hi => sq_control hu (mem_filter.mp hi).1)
    (g _ (fun i hi =>
      ⟨in_primes (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩))
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact (e.bad p hp i (in_primes a) (mem_primes.mp a).2.1 b).2

lemma Local.omit (e : Local w E) (h : Window.Admissible P w)
    (hp : p ∈ w.sample) (hu : 1 ≤ u) (ut : u ≤ w.T) (hd : D ⊆ good w.N u)
    {B : ℝ} (g : ∑ i ∈ D, log i / √i ≤ B) :
    |∑ i ∈ D, E.first i p * edgeWeight u i| ≤
      2 * B := by
  refine weight_charge (a := fun i => E.first i p) ?_
    (fun i hi => edge_control hu (mem_filter.mp (hd hi)).1)
    g
  intro i hi
  change |E.first i p| ≤ 2
  rw [e.linear h ut hp (hd hi),abs_mul]
  rcases h.signed ut hd i hi p hp with a|a <;>
    simpa [a] using e.bound (hd hi)

theorem Local.square_abs (e : Local w E) (hu : 1 ≤ u) :
    |squares w E u| ≤ 2*(u/4+12) := by
  have ht := triangle (s := good w.N (u/2)) hu fun i hi => in_good hi
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hb := (sq_control hu (mem_filter.mp hi).1).1
  rw [abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (e.sq_bound hi).2 hb

end Twist
