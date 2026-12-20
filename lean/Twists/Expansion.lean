import Twists.Cube

open Finset
open scoped symmDiff

namespace Twist

noncomputable def mixedMoment {Ω : Type*} (s : Finset Ω) (I : Finset ℕ)
    (b : ℕ → ℝ) (x : ℕ → Ω → ℝ) (J : Finset ℕ) (j : ℕ) :=
  avg s fun p => word x J p * score I b x p ^ j

variable {Ω : Type*} {s : Finset Ω} {I : Finset ℕ} {x : ℕ → Ω → ℝ}

lemma empty_word (x : ℕ → Ω → ℝ) : word x ∅ = fun _ => 1 := by
  funext p
  simp [word]

lemma mixed_zero (s : Finset Ω) (I : Finset ℕ) (b : ℕ → ℝ) (x : ℕ → Ω → ℝ)
    (J : Finset ℕ) :
    mixedMoment s I b x J 0 = avg s (word x J) := by simp [mixedMoment]

lemma mixed_empty (s : Finset Ω) (I : Finset ℕ) (b : ℕ → ℝ) (x : ℕ → Ω → ℝ)
    (j : ℕ) :
    mixedMoment s I b x ∅ j = avg s fun p => score I b x p ^ j := by
  simp [mixedMoment,word]

lemma expand (hx : Signed s I x) (b : ℕ → ℝ) (J : Finset ℕ) (j : ℕ) :
    mixedMoment s I b x J (j+1) =
    ∑ i ∈ I, b i * mixedMoment s I b x (J ∆ {i}) j := by
  let f := fun p i => b i * (word x (J ∆ {i}) p * score I b x p ^ j)
  calc
    _ = avg s (fun p => ∑ i ∈ I, f p i) := by
      apply avg_congr
      intro p hp
      rw [pow_succ, ← mul_assoc,show score I b x p =
        ∑ i ∈ I, b i * x i p by rfl]
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      unfold f score
      rw [word_flip (hx i hi p hp)]
      ring
    _ = _ := by
      rw [avg_sum]
      exact sum_congr rfl fun i _ =>
        avg_scale s (fun p => word x (J ∆ {i}) p * score I b x p ^ j) (b i)

/-- Exact comparison with the independent cube for all tested mixed
moments, paying the full absolute mass only once per letter. -/
theorem mixed_comparison {m : ℕ} {β : ℝ} (hs : s.Nonempty)
    (hx : Signed s I x) (hb : 0 ≤ β) (hm : Mixed s I x m β) (b : ℕ → ℝ)
    (j : ℕ) {J : Finset ℕ} (hj : J ⊆ I) (h : J.card + j ≤ m) :
    |mixedMoment s I b x J j - mixedMoment I.powerset I b rad J j| ≤
      β * (∑ i ∈ I, |b i|)^j := by
  induction j generalizing J with
  | zero =>
    rw [mixed_zero,mixed_zero,pow_zero,mul_one]
    by_cases e : J = ∅
    · subst J
      rwa [empty_word,empty_word,avg_const hs,avg_const (cube_pos I),sub_self,abs_zero]
    · rw [cube_cancel hj e,sub_zero]
      exact hm J hj e (by simpa using h)
  | succ j ih =>
    rw [expand hx,expand (cube_signs I),← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [pow_succ, ← mul_assoc,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub,abs_mul,mul_comm |b i|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact ih (flip_subset hi hj) (by have := flip_card J i; omega)

end Twist
