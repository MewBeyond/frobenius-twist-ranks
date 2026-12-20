import Twists.ClassLift
import Twists.Mean

open Real

namespace Twist

/-- Arithmetic presentation of the base field of the sample. In a
quadratic compositum we supply the direct product description, the
Frobenius representatives and discriminant divisibility. Class sizes,
relative densities and sign fibres will then be deduced. -/
def Composita (w : Window) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : FiniteDimensional ℚ K)
    (_ : IsGalois ℚ K) (c : K ≃ₐ[ℚ] K) (f : ℕ → K ≃ₐ[ℚ] K),
      Represents w.chosen c f w.T w.H ∧
      ∀ a : ℕ, 0 < a → (a : ℝ) ≤ exp w.T → ¬HasRoot K a →
        ∃ g : ℕ → ℤˣ, (∀ p ∈ w.sample, (g p : ℤ) = symbol a p) ∧
          ∀ e : ℤˣ, ∃ M, w.fields M ∧ RelativeDisc w.chosen M a ∧
            Represents M (c,e) (fun p => (f p,g p)) w.T w.H

theorem Composita.lifts {w : Window} (h : Composita w) : QuadraticLifts w := by
  obtain ⟨K,j,l,t,o,c,f,r,v⟩ := h
  have d := r.degree.trans (IsGalois.card_aut_eq_finrank ℚ K)
  refine ⟨K,j,l,t,o,d.symm,?_⟩
  intro a ha hx hn e he
  obtain ⟨g,hg,b⟩ := v a ha hx hn
  obtain ⟨u,rfl⟩ : ∃ u : ℤˣ, e = ((u : ℤ) : ℝ) := by
    rcases he with h₁|h₂
    · exact ⟨1,by simp [h₁]⟩
    · exact ⟨-1,by simp [h₂]⟩
  obtain ⟨M,m,z,k⟩ := b u
  exact ⟨M,m,k.regular,r.toLift k z ha hx hg⟩

theorem make_core {P : Params} {w : Window} {E : Curve} (h : Window.Admissible P w)
    (r : Window.Chebotarev P w) (q : Composita w) (e : Local w E) (a : Explicit P w E) :
    Core P w E := ⟨h,r,q.lifts,e,a⟩

end Twist
