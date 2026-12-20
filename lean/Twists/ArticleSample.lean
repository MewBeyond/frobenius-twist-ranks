import Twists.Data
import Twists.Event

open Real Finset

namespace Twist

namespace Article

variable {P : Params} {X : ℝ} {w : Window} {E : Curve} {s : Option ℤ}

/-- Exact set interpretation for an arbitrary conjugacy class. -/
theorem sample {G : Type*} [Group G] {c : G} {f : ℕ → G}
    (h : Data P X w E s) (px : 0 < X) (r : Represents w.original c f w.T w.H)
    (root : ∀ p ∈ w.original.sample w.N, E.root p = E.baseRoot * symbol (-(w.N : ℤ)) p) :
    (w.sample : Set ℕ) = {p : ℕ | p.Prime ∧ X < p ∧ p ≤ X+w.H ∧
      ¬p ∣ 2*w.N*w.original.disc ∧ IsConj c (f p) ∧
      ∀ e : ℤ, s = some e → E.root p = e} := by
  ext p
  have i := r.sample w.N p
  rw [h.time,exp_log px] at i
  have j := h.choice
  cases s with
  | none =>
    change w.chosen = w.original at j
    simp [Window.sample,j,i]
  | some e =>
    have g : Restriction w E e := j
    rw [g.sample]
    simp only [rootSample,mem_coe,mem_filter,Set.mem_setOf_eq,Option.some.injEq]
    constructor
    · rintro ⟨hp,hq⟩
      obtain ⟨a,b,d,l,v⟩ := i.mp hp
      exact ⟨a,b,d,l,v,fun _ k => ((root p hp).trans hq).trans k⟩
    · rintro ⟨a,b,d,l,v,q⟩
      have hp := i.mpr ⟨a,b,d,l,v⟩
      exact ⟨hp,(root p hp).symm.trans (q e rfl)⟩

theorem counting (I : Finset ℕ) (q : ℕ → Prop) :
    prob I q = ({p | p ∈ I ∧ q p}.ncard : ℝ) / I.card := by
  classical
  have e : {p | p ∈ I ∧ q p} = (↑(I.filter q) : Set ℕ) := by ext; simp
  rw [e,Set.ncard_coe_finset,prob_eq]

theorem time_bound (h : Data P X w E s) {t : ℝ} (hx : exp (max 1 t) ≤ X) :
    t ≤ w.T ∧ Core P w E := by
  have z := (exp_pos _).trans_le hx
  have j := max_le_iff.mp ((le_log_iff_exp_le z).mpr hx)
  exact ⟨h.time.symm ▸ j.2,h.core ((le_log_iff_exp_le z).mp j.1)⟩

end Article
end Twist
