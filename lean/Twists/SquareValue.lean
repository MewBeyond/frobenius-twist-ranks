import Twists.LowerTriangle
import Twists.Half

open Finset Real

namespace Twist

variable {P : Params} {w : Window} {E : Curve} {u : ℝ}

lemma good_triangle {N : ℕ} (hn : 0 < N) (hu : 1 ≤ u) :
    |(∑ p ∈ good N (u/2), sqWeight u p) - u/4| ≤ 27 + 25*√(1+log N) := by
  have b : (∑ p ∈ bad N (u/2), sqWeight u p) ≤ 25*√(1+log N) := by
    apply le_trans _ (divisorSum (S := bad N (u/2)) hn
      (fun _ hp => ⟨in_primes (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩))
    exact sum_le_sum fun _ hp => (sq_control hu (mem_filter.mp hp).1).2
  have j := triangle_primes hu
  rw [split_primes N] at j
  have t := triangle (s := good N (u/2)) hu fun _ hp => in_good hp
  change (∑ p ∈ good N (u/2), sqWeight u p) ≤ _ at t
  rw [abs_le]
  constructor <;> linarith only [b,j,t,sqrt_nonneg (1+log N)]

/-- Two-sided estimate for the good squares, uniform in the support
length and using the good-prime input only on the late segment. -/
theorem square_value (h : Window.Admissible P w) (e : Local w E)
    (y : Symmetric P w E) (ht : 2 ≤ w.T) (hu : 1 ≤ u) (ut : u ≤ w.T) :
    |squares w E u - u/4| ≤
      27 + 25*√(1+log w.N) + 30*(1+log w.T) + 4*P.symCost/w.T^3 := by
  have b := abs_le.mp (good_triangle h.conductor hu)
  have l := abs_le.mp (centered_head_log e ht hu)
  have g := abs_le.mp (centered_tail y h ht hu ut)
  have eq : squares w E u =
      (∑ i ∈ good w.N (u/2), sqWeight u i) -
        ((∑ i ∈ early w u, U E i * sqWeight u i) +
          ∑ i ∈ late w u, U E i * sqWeight u i) := by
    unfold early late
    rw [sum_filter_add_sum_filter_not,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq,abs_le]
  constructor <;> linarith only [b,l,g]

end Twist
