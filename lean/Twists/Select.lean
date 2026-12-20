import Twists.Reciprocity
import Twists.PrimeSets
import Twists.Kummer

open Real Finset

namespace Twist

/-- The arithmetic interpretation of sign lifts in a quadratic compositum.
The chosen class has a finite Galois field of the stated degree. -/
def QuadraticLifts (w : Window) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : FiniteDimensional ℚ K)
    (_ : IsGalois ℚ K), Module.finrank ℚ K = w.chosen.degree ∧
      ∀ a : ℕ, 0 < a → (a : ℝ) ≤ exp w.T → ¬HasRoot K a →
        w.Splits a (signAt a)

structure Selected (P : Params) (w : Window) (u : ℝ) (D : Finset ℕ) : Prop where
  subset : D ⊆ good w.N u
  card : (D.card : ℝ) ≤ P.pivotCap*w.T
  estimates : ∀ m : ℕ, (m : ℝ)*u ≤ w.T →
    Mixed w.sample (good w.N u \ D) signAt m (P.bias w.T)

variable {P : Params} {w : Window} {u : ℝ}

lemma Window.Admissible.legendre (h : Window.Admissible P w) {a : ℕ}
    (ha : 0 < a) (hx : (a : ℝ) ≤ exp w.T) {p : ℕ} (hp : p ∈ w.sample) :
    signAt a p = 1 ∨ signAt a p = -1 :=
  legendre_sign (h.good_window p hp).1 ha
    (by exact_mod_cast hx.trans_lt (h.good_window p hp).2.1)

lemma Window.Admissible.signed (h : Window.Admissible P w)
    (hu : u ≤ w.T) {I : Finset ℕ} (hi : I ⊆ good w.N u) :
    Signed w.sample I signAt := by
  intro i him p hp
  have g := (mem_filter.mp (hi him)).1
  exact h.legendre (in_primes g).pos
    ((mem_primes.mp g).2.2.trans (exp_le_exp.mpr hu)) hp

/-- One choice of pivots works at every shorter product length. -/
def Common (P : Params) (w : Window) (u : ℝ) (D : Finset ℕ) : Prop :=
  ∀ I ⊆ good w.N u \ D, ∀ v : ℝ, 0 ≤ v → I ⊆ good w.N v →
    ∀ m : ℕ, (m : ℝ)*v ≤ w.T → Mixed w.sample I signAt m (P.bias w.T)

theorem select_all (h : Window.Admissible P w)
    (r : Window.Chebotarev P w) (q : QuadraticLifts w) (hb : P.bias w.T ≤ 1)
    (hu : 0 ≤ u) : ∃ D, Selected P w u D ∧ Common P w u D ∧
      (D.card : ℝ) ≤ 2*log w.chosen.degree := by
  obtain ⟨K,f,c,t,g,he,hq⟩ := q
  obtain ⟨D,hd,_,hc,hn⟩ := field_pivots K (P := good w.N u) (fun _ hi => in_good hi)
  rw [he] at hc
  have a : Common P w u D := by
    intro I hi v hv hg m hm J hj hj' hcard
    obtain ⟨ha,hs⟩ := support_size (hj.trans hg)
    have hx : (number J : ℝ) ≤ exp w.T :=
      hs.trans (exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (J.card : ℝ) ≤ m) hv).trans hm))
    have e : avg w.sample (word signAt J) = avg w.sample (signAt (number J)) :=
      avg_congr fun p hp => sign_product (h.good_window p hp).1 J
    rw [e]
    exact h.character r hb (fun _ hp => h.legendre ha hx hp)
      ha hx (hq _ ha hx (hn J (hj.trans hi) hj'))
  exact ⟨D,⟨hd,(pivots_log hc).trans h.degree,
    a _ (Subset.refl _) u hu sdiff_subset⟩,a,pivots_log hc⟩

theorem select_primes (h : Window.Admissible P w)
    (r : Window.Chebotarev P w) (q : QuadraticLifts w) (hb : P.bias w.T ≤ 1)
    (hu : 0 ≤ u) : ∃ D, Selected P w u D := by
  obtain ⟨D,d,_⟩ := select_all h r q hb hu
  exact ⟨D,d⟩

end Twist
