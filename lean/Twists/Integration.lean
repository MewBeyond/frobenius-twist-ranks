import Twists.Uniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Real MeasureTheory intervalIntegral

namespace Twist

noncomputable def densityWeight (v : ℝ) := v⁻¹ / log v ^ 2

noncomputable def removeLog (X Y : ℝ) (A : ℝ → ℝ) :=
  A Y * (log Y)⁻¹ + ∫ v in X..Y, A v * densityWeight v

noncomputable def affine (X δ b v : ℝ) := δ*(v-X)+b

variable {X Y δ b : ℝ}

lemma density_deriv {v : ℝ} (hv : 1 < v) :
    HasDerivAt (fun x : ℝ => -(log x)⁻¹) (densityWeight v) v := by
  have h := ((Real.hasDerivAt_log (zero_lt_one.trans hv).ne').inv (log_pos hv).ne').neg
  simpa [densityWeight,neg_div] using h

lemma density_continuous (hx : 1 < X) (h : X ≤ Y) :
    ContinuousOn densityWeight (Set.uIcc X Y) := by
  rw [Set.uIcc_of_le h]
  have a : ∀ x ∈ Set.Icc X Y, x ≠ 0 :=
    fun x i => (zero_lt_one.trans (hx.trans_le i.1)).ne'
  exact (continuousOn_id.inv₀ a).div ((continuousOn_id.log a).pow 2)
    (fun _ i => pow_ne_zero _ (log_pos (hx.trans_le i.1)).ne')

lemma affine_integrable (hx : 1 < X) (h : X ≤ Y) (δ b : ℝ) :
    IntervalIntegrable (fun v => affine X δ b v * densityWeight v) volume X Y :=
  (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add continuousOn_const).mul
    (density_continuous hx h)).intervalIntegrable

theorem affine_value (hx : 1 < X) (h : X ≤ Y) (δ b : ℝ) :
    removeLog X Y (affine X δ b) =
      δ * (∫ v in X..Y, (log v)⁻¹) + b * (log X)⁻¹ := by
  have a : ∀ x ∈ Set.uIcc X Y, HasDerivAt (affine X δ b) δ x := by
    intro x _
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const X).const_mul δ).add_const b
  have g := integral_mul_deriv_eq_deriv_mul a (fun v hv =>
    density_deriv (hx.trans_le ((Set.uIcc_of_le h) ▸ hv : v ∈ Set.Icc X Y).1))
    (intervalIntegrable_const (c := δ)) (density_continuous hx h).intervalIntegrable
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg] at g
  rw [removeLog,g,affine,affine]
  ring

theorem remove_mono {A B : ℝ → ℝ} (hx : 1 < X) (h : X ≤ Y)
    (ha : IntervalIntegrable (fun v => A v * densityWeight v) volume X Y)
    (hb : IntervalIntegrable (fun v => B v * densityWeight v) volume X Y)
    (hm : ∀ v ∈ Set.Icc X Y, A v ≤ B v) :
    removeLog X Y A ≤ removeLog X Y B := by
  unfold removeLog
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (hm Y ⟨h,le_rfl⟩)
      (inv_nonneg.mpr (log_pos (hx.trans_le h)).le)
  · apply integral_mono_on h ha hb
    intro v hv
    exact mul_le_mul_of_nonneg_right (hm v hv)
      (div_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hx.trans_le hv.1)).le) (sq_nonneg _))

end Twist
