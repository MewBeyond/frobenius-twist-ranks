import Twists.Mertens
import Twists.Steps
import Twists.Curve

open Real Finset MeasureTheory

namespace Twist

noncomputable def primeStep (p : ℕ) :=
  (Set.Ici (log p)).indicator (fun _ => log p / p)

noncomputable def primeStairs (u : ℝ) := ∑ p ∈ smallPrimes (exp (u/2)), primeStep p

variable {u : ℝ} {p : ℕ}

theorem stair_value {v : ℝ} (h : v ≤ u/2) :
    primeStairs u v = ∑ p ∈ smallPrimes (exp v), log p / p := by
  have eq : (smallPrimes (exp (u/2))).filter (fun p : ℕ => log p ≤ v) =
      smallPrimes (exp v) := by
    ext i
    rw [mem_filter,mem_smallPrimes (exp_pos _).le,mem_smallPrimes (exp_pos _).le]
    by_cases k : Nat.Prime i
    · rw [log_le_iff_le_exp (by exact_mod_cast k.pos : (0 : ℝ) < i)]
      exact ⟨fun j => ⟨k,j.2⟩,fun j => ⟨⟨k,j.2.trans (exp_le_exp.mpr h)⟩,j.2⟩⟩
    · simp [k]
  rw [primeStairs,sum_apply,← eq,sum_filter]
  exact sum_congr rfl fun i _ => by simp [primeStep,Set.indicator]

lemma step_integrable (h : 0 ≤ u) (i : ℕ) :
    IntervalIntegrable (primeStep i) volume 0 u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  apply IntegrableOn.indicator _ measurableSet_Ici
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp intervalIntegrable_const

lemma step_value (hu : 1 ≤ u) (h : p ∈ smallPrimes (exp (u/2))) :
    (∫ v in (0 : ℝ)..(u/2), primeStep p v) = u/2 * sqWeight u p := by
  obtain ⟨hp,hq⟩ := (mem_smallPrimes (exp_pos _).le).mp h
  have v : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have l : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have a := (log_le_iff_le_exp v).mpr hq
  have k : Set.Ioc 0 (u/2) ∩ Set.Ici (log p) = Set.Icc (log p) (u/2) := by
    ext x
    exact ⟨fun j => ⟨j.2,j.1.2⟩, fun j => ⟨⟨l.trans_le j.1,j.2⟩,j.1⟩⟩
  rw [primeStep,intervalIntegral.integral_of_le (l.le.trans a),setIntegral_indicator
    measurableSet_Ici,k,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le a,
    intervalIntegral.integral_const,smul_eq_mul,sqWeight,taper,tent]
  have := zero_lt_one.trans_le hu
  field_simp

theorem stairs_integral (hu : 1 ≤ u) :
    (∫ v in (0 : ℝ)..(u/2), primeStairs u v) =
      u/2 * ∑ p ∈ smallPrimes (exp (u/2)), sqWeight u p := by
  have h : 0 ≤ u/2 := by linarith
  simp_rw [primeStairs,sum_apply]
  rw [intervalIntegral.integral_finset_sum (fun i _ => step_integrable h i),mul_sum]
  exact sum_congr rfl fun _ hp => step_value hu hp

end Twist
