import Twists.Composita
import Twists.SignClass
import Twists.CorollaryR

open Real Finset

namespace Twist

def Request (w : Window) (E : Curve) : Option ℤ → Prop
  | none => w.chosen = w.original
  | some s => Restriction w E s

/-- Data in X units. The original class is given by an arbitrary
representative, also when a sign is imposed. -/
structure Data (P : Params) (X : ℝ) (w : Window) (E : Curve) (s : Option ℤ) : Prop where
  time : w.T = log X
  level : (w.N : ℝ) ≤ P.K * X^P.kappa
  positive : 0 < w.N
  degree : log (2 * (w.original.disc : ℝ)) + w.original.degree * log X ≤
    P.K * (X^P.lam * (log X)^P.B)
  window : X^P.theta ≤ w.H ∧ w.H ≤ X
  base : ∃ (G : Type) (_ : Group G) (_ : Finite G) (c : G) (f : ℕ → G),
    Represents w.original c f w.T w.H
  choice : Request w E s
  genuine : w.fields w.chosen
  field : Composita w
  smooth : CorollaryR P w
  localData : Local w E
  formula : Explicit P w E

variable {P : Params} {X : ℝ} {w : Window} {E : Curve} {s : Option ℤ}

theorem Data.step (h : Data P X w E s) : Step w.original w.chosen w.N := by
  have j := h.choice
  cases s with
  | some e => exact (show Restriction w E e from j).step
  | none =>
    change w.chosen = w.original at j
    rw [j]
    obtain ⟨G,i,l,c,f,r⟩ := h.base
    have := h.positive
    refine ⟨by omega,?_⟩
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    nlinarith [r.disc]

lemma Data.regular (h : Data P X w E s) :
    Regular w.original w.T w.H ∧ Regular w.chosen w.T w.H := by
  obtain ⟨G,i,l,c,f,r⟩ := h.base
  obtain ⟨K,j,m,t,g,c',f',r',_⟩ := h.field
  exact ⟨r.regular,r'.regular⟩

theorem Data.admissible (h : Data P X w E s) (hx : exp 1 ≤ X) :
    Window.Admissible P w := by
  have px := (exp_pos _).trans_le hx
  have t : 1 ≤ log X := (le_log_iff_exp_le px).mpr hx
  refine ⟨h.time.symm ▸ t,?_,?_,h.positive,?_,?_,h.regular.1,h.regular.2,h.step,h.genuine⟩
  · rw [h.time,mul_comm,← rpow_def_of_pos px]
    exact h.window.1
  · rw [h.time,exp_log px]
    exact h.window.2
  · rw [h.time,mul_comm P.kappa,← rpow_def_of_pos px]
    exact h.level
  · rw [Cell.cost,Params.scale,h.time,exp_add,mul_comm P.lam,mul_comm P.B,
      ← rpow_def_of_pos px,← rpow_def_of_pos (zero_lt_one.trans_le t)]
    exact h.degree

theorem Data.core (h : Data P X w E s) (hx : exp 1 ≤ X) : Core P w E :=
  make_core (h.admissible hx) h.smooth.specialize h.field h.localData h.formula

theorem Data.odd (h : Data P X w E (some (-1))) : Force w E (-1) :=
  (show Restriction w E (-1) from h.choice).force

end Twist
