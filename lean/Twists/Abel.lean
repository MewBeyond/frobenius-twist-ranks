import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset Real

namespace Twist

noncomputable def prefixSum (s : Finset ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ s with j ≤ i, a j

/-- Finite Abel summation with a general telescoping majorant. -/
theorem abel {s : Finset ℕ} {a b : ℕ → ℝ} {f : ℝ → ℝ} {l U : ℝ}
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → b j ≤ b i)
    (hw : ∀ i ∈ s, l ≤ b i ∧ b i ≤ U)
    (hlo : 0 ≤ l) (hi : l ≤ U)
    (hf : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y)
    (h : ∀ i ∈ s, ∀ v, 0 ≤ v → v ≤ b i →
      |prefixSum s a i| * (b i - v) ≤ f (b i) - f v) :
    |∑ i ∈ s, a i * (b i - l)| ≤ f U - f l := by
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using sub_nonneg.mpr (hf _ _ hlo hi)
    let m := s.max' hs
    have hmem : m ∈ s := s.max'_mem hs
    have hmax : ∀ i ∈ s, i ≤ m := fun i hi => s.le_max' i hi
    have hn := hlo.trans (hw m hmem).1
    have hp : ∀ i ∈ s.erase m, prefixSum (s.erase m) a i = prefixSum s a i := by
      intro i h'
      have hlt := lt_of_le_of_ne (hmax _ (mem_erase.mp h').2) (mem_erase.mp h').1
      unfold prefixSum
      rw [filter_erase, erase_eq_of_notMem]
      exact fun h'' => (not_le.mpr hlt) (mem_filter.mp h'').2
    have step := ih (s.erase m) (erase_ssubset hmem) (l := b m)
      (fun i h' j h'' => hm i (mem_erase.mp h').2 j (mem_erase.mp h'').2)
      (fun i h' => ⟨hm i (mem_erase.mp h').2 m hmem (hmax i (mem_erase.mp h').2),
        (hw i (mem_erase.mp h').2).2⟩) hn (hw m hmem).2
      (fun i h' => by rw [hp i h']; exact h i (mem_erase.mp h').2)
    have eq : (∑ i ∈ s, a i * (b i - l)) =
        (∑ i ∈ s.erase m, a i * (b i - b m)) + prefixSum s a m * (b m - l) := by
      unfold prefixSum
      rw [filter_eq_self.mpr hmax, sum_erase_eq_sub hmem, sub_self, mul_zero,
        sub_zero, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq]
    refine (abs_add_le _ _).trans ((add_le_add step (show |prefixSum s a m * (b m - l)| ≤ f (b m) - f l from ?_)).trans ?_)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw m hmem).1)]
      exact h m hmem l hlo (hw m hmem).1
    · linarith

theorem abel_constant {s : Finset ℕ} {a b : ℕ → ℝ} {K U : ℝ}
    (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → b j ≤ b i)
    (hw : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ U)
    (h : ∀ i ∈ s, |prefixSum s a i| ≤ K) :
    |∑ i ∈ s, a i * b i| ≤ K * U := by
  have e := abel (a := a) (f := fun x => K * x) hm hw le_rfl hU
    (fun _ _ _ hx => mul_le_mul_of_nonneg_left hx hK)
    (fun i hi x _ hx => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_right (h i hi) (sub_nonneg.mpr hx))
  simpa using e

end Twist
