import Twists.Abel

open Finset Real

namespace Twist

lemma abel_difference {v b x : ℝ} (hv : 0 < v) (hx : 0 ≤ x) (hb : x ≤ b)
    (h : b ≤ 1/v) : √v * (b-x) ≤ 2*(√b-√x) := by
  have bh := hx.trans hb
  have d := sub_nonneg.mpr (sqrt_le_sqrt hb)
  have k : √v * √b ≤ 1 := by
    rw [← Real.sqrt_mul hv.le]
    have h' := sqrt_le_sqrt ((le_div_iff₀' hv).mp h)
    simpa using h'
  have k' : √v * (√b+√x) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb) (sqrt_nonneg v)]
  calc
    _ = √v * (√b+√x) * (√b-√x) := by
      rw [mul_assoc, show (√b+√x)*(√b-√x) = b-x by
        nlinarith [sq_sqrt bh, sq_sqrt hx]]
    _ ≤ _ := mul_le_mul_of_nonneg_right k' d

/-- The square-root prefix estimate, with the endpoint cost paid just once. -/
theorem abel_sqrt {s : Finset ℕ} {a b : ℕ → ℝ} {K y : ℝ}
    (hK : 0 ≤ K) (hy : 0 < y)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → b j ≤ b i)
    (hw : ∀ i ∈ s, y ≤ i ∧ 0 ≤ b i ∧ b i ≤ 1/i)
    (h : ∀ i ∈ s, |prefixSum s a i| ≤ K * √i) :
    |∑ i ∈ s, a i * b i| ≤ 2*K / √y := by
  have r := abel (s := s) (a := a) (l := 0) (U := 1/y)
    (f := fun x => 2*K * √x) hm
    (fun i hi => ⟨(hw i hi).2.1,
      (hw i hi).2.2.trans (one_div_le_one_div_of_le hy (hw i hi).1)⟩)
    le_rfl (by positivity)
    (fun _ _ _ hxy => mul_le_mul_of_nonneg_left (sqrt_le_sqrt hxy) (by positivity))
    (fun i hi x hx hxb => by
      have hc := abel_difference (hy.trans_le (hw i hi).1) hx hxb (hw i hi).2.2
      calc
        _ ≤ K * √i * (b i - x) :=
          mul_le_mul_of_nonneg_right (h i hi) (sub_nonneg.mpr hxb)
        _ = K * (√i * (b i - x)) := mul_assoc _ _ _
        _ ≤ K * (2*(√(b i)-√x)) := mul_le_mul_of_nonneg_left hc hK
        _ = _ := by ring)
  simpa [Real.sqrt_div zero_le_one, div_eq_mul_inv] using r

end Twist
