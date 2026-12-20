import Twists.Integration

open Finset MeasureTheory Real

namespace Twist

variable {X Y : ℝ} {p : ℕ} {s : Finset ℕ}

noncomputable def increment (p : ℕ) :=
  (Set.Ici (p : ℝ)).indicator (fun v => log p * densityWeight v)

lemma integrable_increment (hx : 1 < X) (h : X ≤ Y) (p : ℕ) :
    IntervalIntegrable (increment p) volume X Y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  apply IntegrableOn.indicator _ measurableSet_Ici
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp
    (((density_continuous hx h).intervalIntegrable).const_mul _)

theorem integrate_increment (hx : 1 < X) (hp : X < p) (hq : (p : ℝ) ≤ Y) :
    (∫ v in X..Y, increment p v) = 1 - log p * (log Y)⁻¹ := by
  have k : Set.Ioc X Y ∩ Set.Ici (p : ℝ) = Set.Icc (p : ℝ) Y := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hp.trans_le h.1,h.2⟩,h.1⟩⟩
  have a := hx.trans hp
  have t : ∀ x ∈ Set.uIcc (p : ℝ) Y,
      HasDerivAt (fun v : ℝ => -(log v)⁻¹) (densityWeight x) x := by
    rw [Set.uIcc_of_le hq]
    exact fun _ h => density_deriv (a.trans_le h.1)
  rw [increment,intervalIntegral.integral_of_le (hp.le.trans hq),
    setIntegral_indicator measurableSet_Ici,k,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt t
      (density_continuous a hq).intervalIntegrable]
  linarith only [mul_inv_cancel₀ (log_pos a).ne']

lemma log_steps (s : Finset ℕ) :
    (fun v => logCount s v * densityWeight v) = ∑ p ∈ s, increment p := by
  funext v
  rw [sum_apply,logCount,sum_filter,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : (p : ℝ) ≤ v <;> simp [increment,Set.indicator,h]

theorem integration_count (hx : 1 < X) (h : X ≤ Y)
    (hs : ∀ p ∈ s, X < p ∧ (p : ℝ) ≤ Y) :
    removeLog X Y (logCount s) = s.card := by
  have g := intervalIntegral.integral_finset_sum
    (s := s) (f := increment) (fun p _ => integrable_increment hx h p)
  have gg : (fun v => ∑ i ∈ s, increment i v) =
      (fun v => logCount s v * densityWeight v) := by
    rw [log_steps]
    funext v
    exact (sum_apply _ _ _).symm
  rw [gg] at g
  have eq : (∑ p ∈ s, ∫ v in X..Y, increment p v) =
      ∑ p ∈ s, (1 - log p * (log Y)⁻¹) :=
    sum_congr rfl fun i hi => integrate_increment hx (hs i hi).1 (hs i hi).2
  rw [removeLog,g,eq,sum_sub_distrib,← sum_mul,logCount,
      filter_eq_self.mpr (fun i hi => (hs i hi).2)]
  simp

end Twist
