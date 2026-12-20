import Twists.Exponential

open Finset Real

namespace Twist

variable {ε c : ℝ} {P : Params}

/-- The integer threshold version in the statement of Theorem 1. -/
theorem theorem1 (P : Params) (he : 0 < ε) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧ ∀ R : ℕ, 2 ≤ R →
        prob w.sample (fun p => R ≤ E.rank p) ≤
          C * exp (-(P.exponent-ε) * (R * log R)) := by
  let b := max (P.exponent/2) (P.exponent-ε)
  have p : 0 < b := (half_pos P.exponent_pos).trans_le (le_max_left _ _)
  have a : b < P.exponent := max_lt (half_lt_self P.exponent_pos) (sub_lt_self _ he)
  obtain ⟨C,t,k,g⟩ := uniform_tail p a
  refine ⟨C,t,k,?_⟩
  intro w hw E h
  obtain ⟨s,v⟩ := g w hw E h
  refine ⟨s,?_⟩
  intro R hr
  have e : prob w.sample (fun p => R ≤ E.rank p) = tail w.sample E.rank R := by
    simp [tail]
  rw [e]
  have one : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  exact (v R (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (decay_mono (le_max_right _ _) one) k.le)

theorem theorem1_moment (hc : 0 < c) (h : c < P.exponent) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧
      avg w.sample (fun p => exp (c*E.rank p*log (2+E.rank p))) ≤ C :=
  uniform_moment hc h

theorem algebraic_tail (P : Params) (he : 0 < ε) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → WeakBSD w E →
      w.sample.Nonempty ∧ ∀ R : ℕ, 2 ≤ R →
        prob w.sample (fun p => R ≤ E.algebraic p) ≤
          C * exp (-(P.exponent-ε) * (R * log R)) := by
  obtain ⟨C,t,k,g⟩ := theorem1 P he
  refine ⟨C,t,k,?_⟩
  intro w hw E h z
  obtain ⟨s,v⟩ := g w hw E h
  refine ⟨s,?_⟩
  intro R hr
  exact le_trans (prob_mono fun p hp q => (z p hp) ▸ q) (v R hr)

theorem algebraic_moment (hc : 0 < c) (h : c < P.exponent) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → WeakBSD w E →
      w.sample.Nonempty ∧
      avg w.sample (fun p => exp (c*E.algebraic p*log (2+E.algebraic p))) ≤ C := by
  obtain ⟨C,t,k,g⟩ := theorem1_moment hc h
  refine ⟨C,t,k,?_⟩
  intro w hw E hE z
  obtain ⟨s,v⟩ := g w hw E hE
  exact ⟨s,le_trans (avg_mono fun p hp => by rw [z p hp]) v⟩

end Twist
