import Twists.ClassLift
import Twists.Curve

open Finset Real

namespace Twist

noncomputable def rootSample (F : Cell) (N : ℕ) (E : Curve) (s : ℤ) :=
  (F.sample N).filter fun p => E.baseRoot * symbol (-(N : ℤ)) p = s

structure Restriction (w : Window) (E : Curve) (s : ℤ) : Prop where
  step : Step w.original w.chosen w.N
  sample : w.sample = rootSample w.original w.N E s

variable {G : Type*} [Group G] {w : Window} {E : Curve} {s : ℤ}
    {c : G} {f : ℕ → G}

theorem Restriction.force (l : Restriction w E s) : Force w E s := by
  intro p hp
  rw [l.sample] at hp
  exact (mem_filter.mp hp).2

lemma sign_in_base (r : Represents w.original c f w.T w.H) (χ : G →* ℤˣ)
    (h : ∀ p ∈ w.original.sample w.N, symbol (-(w.N : ℤ)) p = (χ (f p) : ℤ))
    (p : ℕ) (hp : p ∈ w.original.sample w.N) :
    symbol (-(w.N : ℤ)) p = (χ c : ℤ) := by
  have g := ((r.sample w.N p).mp hp).2.2.2.2
  rw [h p hp,character_class χ g]

theorem sign_incompatible (r : Represents w.original c f w.T w.H) (χ : G →* ℤˣ)
    (h : ∀ p ∈ w.original.sample w.N, symbol (-(w.N : ℤ)) p = (χ (f p) : ℤ))
    (hs : E.baseRoot * (χ c : ℤ) ≠ s) :
    rootSample w.original w.N E s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨a,b⟩ := mem_filter.mp hp
  exact hs (by rwa [← sign_in_base r χ h p a])

theorem sign_compatible (r : Represents w.original c f w.T w.H) (χ : G →* ℤˣ)
    (h : ∀ p ∈ w.original.sample w.N, symbol (-(w.N : ℤ)) p = (χ (f p) : ℤ))
    (hs : E.baseRoot * (χ c : ℤ) = s) (he : w.chosen = w.original)
    (n : 0 < w.N) : Restriction w E s := by
  constructor
  · rw [he]
    refine ⟨by omega,?_⟩
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    nlinarith [r.disc]
  rw [Window.sample,he,rootSample]
  symm
  apply filter_eq_self.mpr
  intro p hp
  rwa [sign_in_base r χ h p hp]

theorem sign_adjoined {e : ℤˣ} {g : ℕ → ℤˣ} (r : Represents w.original c f w.T w.H)
    (m : Represents w.chosen (c,e) (fun p => (f p,g p)) w.T w.H)
    (d : RelativeDisc w.original w.chosen w.N)
    (h : ∀ p ∈ w.original.sample w.N, symbol (-(w.N : ℤ)) p = (g p : ℤ))
    (hs : E.baseRoot * (e : ℤ) = s) (he : E.baseRoot ≠ 0)
    (n : 0 < w.N) : Restriction w E s := by
  refine ⟨(r.above m d n).2.2,?_⟩
  ext p
  have ha : ∀ i : ℕ, i.Prime → exp w.T < i → ¬i ∣ 2*w.N → ¬i ∣ w.N :=
    fun _ _ _ hi q => hi (dvd_mul_of_dvd_right q 2)
  rw [Window.sample,r.tagged m d ha,rootSample,mem_filter]
  apply and_congr_right
  intro hp
  rw [h p hp,← hs,mul_right_inj' he]
  exact ⟨fun u => congrArg Units.val u,Units.ext⟩

end Twist
