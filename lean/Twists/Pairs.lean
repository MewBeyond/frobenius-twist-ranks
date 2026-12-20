import Twists.Factorial

open Finset Real

namespace Twist

/-- Counting all ordered pairs by the larger index, with the diagonal
included twice. -/
lemma ordered_pair {s : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i)^2 ≤ 2 * ∑ i ∈ s, a i * ∑ j ∈ s with j ≤ i, a j := by
  let f := fun i j => if j ≤ i then a i * a j else 0
  have e : (∑ i ∈ s, ∑ j ∈ s, f i j) =
      ∑ i ∈ s, a i * ∑ j ∈ s with j ≤ i, a j := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_filter]
  rw [← e,sq, two_mul]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, a i * a j := by simp_rw [sum_mul,mul_sum]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have h := mul_nonneg (ha i hi) (ha j hj)
      by_cases he : j ≤ i
      · by_cases hb : i ≤ j <;> simp [f,he,hb,mul_comm (a j),h]
      · simp [f,he,le_of_not_ge he,mul_comm]
    _ = _ := by simp_rw [sum_add_distrib]; rw [sum_comm (f := fun i j => f j i)]

lemma prime_tri_step {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i) :
    (∑ p ∈ s, log p / p)^2 ≤
    2 * ∑ p ∈ s, (log p / p) * (log p + 3) := by
  have ha (p) (h : p ∈ s) : 0 ≤ log p / p :=
    div_nonneg (logPrime (hp p h)) (Nat.cast_nonneg _)
  apply (ordered_pair ha).trans
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p h => ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (ha p h)
  apply prime_over (by exact_mod_cast (hp p h).one_lt.le)
  intro j hj
  exact ⟨hp j (mem_filter.mp hj).1, by exact_mod_cast (mem_filter.mp hj).2⟩

end Twist
