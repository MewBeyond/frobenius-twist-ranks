import Twists.Abel
import Twists.Chebyshev

open Finset Real

namespace Twist

/-- The portion of the cutoff shape used after applying the smooth input.
A plateau to 1/8 and reflection about 1/4 fix the three integrals. -/
structure Cut (ψ : ℝ → ℝ) : Prop where
  bounds : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1
  left : ∀ v, v ≤ 1/8 → ψ v = 1
  right : ∀ v, 3/8 ≤ v → ψ v = 0
  reflect : ∀ v, ψ v + ψ (1/2 - v) = 1

noncomputable def middle (ψ : ℝ → ℝ) (v : ℝ) := 1 - ψ v - ψ (1-v)
noncomputable def bump (ψ : ℝ → ℝ) (v : ℝ) := ψ v - ψ (2*v)
noncomputable def mirror (ψ : ℝ → ℝ) (v : ℝ) := bump ψ (1-v)

/-- Only three fixed tests and their integrals are used. -/
def Test (ψ f : ℝ → ℝ) (c : ℝ) : Prop :=
  (f = middle ψ ∧ c = 1/2) ∨ (f = bump ψ ∧ c = 1/8) ∨
  (f = mirror ψ ∧ c = 1/8)

noncomputable def weighted (s : Finset ℕ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ s, f (((i : ℝ)-x)/y) * log i

noncomputable def core (ψ : ℝ → ℝ) (X h y t : ℝ) :=
  1 - ψ ((t-X)/y) - ψ ((X+h-t)/y)

noncomputable def smoothed (s : Finset ℕ) (ψ : ℝ → ℝ) (X h y : ℝ) :=
  ∑ i ∈ s, core ψ X h y i * log i

theorem initial_sum (s : Finset ℕ) (ψ : ℝ → ℝ) (X h : ℝ) (hh : 0 < h) :
    smoothed s ψ X h h = weighted s (middle ψ) X h := by
  unfold smoothed weighted
  refine sum_congr rfl fun i _ => ?_
  unfold middle core
  rw [show 1 - (i-X)/h = (X+h-i)/h by field_simp; ring]

theorem halve_sum (s : Finset ℕ) (ψ : ℝ → ℝ) (X h y : ℝ) (hy : 0 < y) :
    smoothed s ψ X h (y/2) =
      smoothed s ψ X h y + weighted s (bump ψ) X y +
      weighted s (mirror ψ) (X+h-y) y := by
  unfold smoothed weighted
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold mirror core bump
  rw [show 1 - (i-(X+h-y))/y = (X+h-i)/y by field_simp; ring,
    show (i-X)/(y/2) = 2*((i-X)/y) by ring,
    show (X+h-i)/(y/2) = 2*((X+h-i)/y) by ring]
  ring

/-- An error bound for all translated copies contained in the window.
No interval indicator is among these tests. -/
def SmoothBound (s : Finset ℕ) (ψ : ℝ → ℝ) (X H δ E : ℝ) : Prop :=
  ∀ f c, Test ψ f c → ∀ x y, X ≤ x → 1 ≤ y → x+y ≤ X+H →
    |weighted s f x y - δ * (y*c)| ≤ E

end Twist
