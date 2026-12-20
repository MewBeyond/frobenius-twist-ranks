import Twists.TwoRows

open Real Finset MeasureTheory

namespace Twist
namespace Turan

noncomputable def triangle (x : ℝ) := max (1 - |x|) 0
noncomputable def segment (x : ℝ) := (Set.Ioc x (x+1)).indicator (fun _ => (1 : ℝ))

lemma product (x y : ℝ) :
    (fun t => segment x t * segment y t) =
      (Set.Ioc (max x y) (min (x+1) (y+1))).indicator (fun _ => (1 : ℝ)) := by
  rw [← Set.Ioc_inter_Ioc]
  funext t
  by_cases a : t ∈ Set.Ioc x (x+1) <;> by_cases b : t ∈ Set.Ioc y (y+1) <;>
    simp [segment,Set.indicator,a,b]

lemma product_integrable (x y : ℝ) :
    Integrable (fun t => segment x t * segment y t) volume := by
  rw [product,integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

lemma overlap (x y : ℝ) :
    (∫ t, segment x t * segment y t) = triangle (x-y) := by
  rw [show (fun t => segment x t * segment y t) = _ from product x y,
    integral_indicator_const _ measurableSet_Ioc,volume_real_Ioc,smul_eq_mul,mul_one,triangle]
  congr 1
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left (by linarith only [h]),abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,min_eq_right (by linarith only [h]),abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem triangle_positive : Positive triangle := by
  intro ι s x a
  let F := fun (i j : ι) (t : ℝ) => (a i * a j) * (segment (x i) t * segment (x j) t)
  have hf (i j : ι) : Integrable (F i j) volume :=
    (product_integrable (x i) (x j)).const_mul _
  have e (i j : ι) : ∫ t, F i j t = a i * a j * triangle (x i - x j) := by
    unfold F
    rw [integral_const_mul,overlap]
  have m (t : ℝ) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, F i j t := by
    have p : (∑ i ∈ s, ∑ j ∈ s, F i j t) = (∑ i ∈ s, a i * segment (x i) t)^2 := by
      rw [sq,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold F
      ring
    exact p.symm ▸ sq_nonneg _
  have g := integral_nonneg (μ := volume) (f := fun t => ∑ i ∈ s, ∑ j ∈ s, F i j t) m
  rw [integral_finset_sum s (fun i _ => integrable_finset_sum s (fun j _ => hf i j))] at g
  simpa only [integral_finset_sum s (fun j _ => hf _ j),e] using g

theorem triangle_test : TestFunction triangle := by
  refine ⟨?_,?_,?_,?_,triangle_positive⟩
  · unfold triangle
    fun_prop
  · intro x
    simp [triangle]
  · norm_num [triangle]
  · intro x hx
    exact max_eq_right (sub_nonpos.mpr hx)

end Turan
end Twist
