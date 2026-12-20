import Twists.Mean

open Finset Real

namespace Twist

/-- Choose a single set of pivots for the whole score and all its bands. -/
theorem common_selection {P : Params} {w : Window} {E : Curve} {u : ℝ}
    (h : Core P w E) (hb : P.bias w.T ≤ 1) (hu : 0 ≤ u) :
    ∃ D, Selected P w u D ∧ Common P w u D := by
  obtain ⟨D,d,a,_⟩ := select_all h.data h.smooth h.lifts hb hu
  exact ⟨D,d,a⟩

end Twist
