import Twists.EdgeLayers

open Real Finset

namespace Twist
namespace Band

variable {P : Params} {c : ℝ}

/-- The first critical coefficient allows every fixed linear tilt.
The second coefficient can be arbitrarily close to the same value. -/
theorem endpoint_moment (hc : 0 ≤ c) (hl : c < P.exponent) (A : ℝ) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧ avg w.sample (fun p => weight P c A (E.rank p)) ≤ C := by
  obtain ⟨K,t,_,f⟩ := endpoint_tail P
  obtain ⟨C,p,g⟩ := integrate hc (below K A hl)
  refine ⟨C,t,p,?_⟩
  intro w hw E h
  obtain ⟨s,v⟩ := f w hw E h
  exact ⟨s,g w.sample E.rank s v⟩

theorem first_critical (P : Params) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧ exponentialMean w.sample E.rank P.exponent ≤ C := by
  simpa [weight,exponentialMean,rankWeight] using
    endpoint_moment le_rfl P.exponent_pos 0

/-- At the second endpoint a fixed linear subtraction suffices. -/
theorem both_critical (P : Params) :
    ∃ D C T₀ : ℝ, 0 < D ∧ 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧
      avg w.sample (fun p => weight P P.exponent (-D) (E.rank p)) ≤ C := by
  obtain ⟨K,t,hK,f⟩ := endpoint_tail P
  obtain ⟨C,p,g⟩ := integrate P.exponent_pos.le (at_edge P K)
  refine ⟨K+2*P.exponent*log 2+1,C,t,?_,p,?_⟩
  · have b := P.exponent_pos
    have l := log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  intro w hw E h
  obtain ⟨s,v⟩ := f w hw E h
  exact ⟨s,g w.sample E.rank s v⟩

theorem algebraic_edge (P : Params) :
    ∃ K T₀ : ℝ, 0 < K ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → WeakBSD w E →
      w.sample.Nonempty ∧ ∀ R : ℝ, 2 ≤ R → tail w.sample E.algebraic R ≤ edge P K R := by
  obtain ⟨K,t,hK,f⟩ := endpoint_tail P
  refine ⟨K,t,hK,?_⟩
  intro w hw E h z
  obtain ⟨s,v⟩ := f w hw E h
  refine ⟨s,fun R hr => le_trans (prob_mono fun p hp u => ?_) (v R hr)⟩
  simpa only [z p hp] using u

theorem algebraic_weight (hc : 0 ≤ c) (hl : c < P.exponent) (A : ℝ) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E → WeakBSD w E →
      w.sample.Nonempty ∧ avg w.sample (fun p => weight P c A (E.algebraic p)) ≤ C := by
  obtain ⟨C,t,hC,f⟩ := endpoint_moment hc hl A
  refine ⟨C,t,hC,?_⟩
  intro w hw E h z
  obtain ⟨s,v⟩ := f w hw E h
  exact ⟨s,le_trans (avg_mono fun p hp => by rw [z p hp]) v⟩

end Band
end Twist
