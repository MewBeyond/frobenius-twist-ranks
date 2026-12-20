import Twists.Layers
import Twists.UniformTail

open Finset Real

namespace Twist

variable {r : ℕ → ℕ} {a c : ℝ}

theorem sumFromTail {K : ℝ} (hK : 0 < K) (hc : 0 < c) (ha : c < a) (s : Finset ℕ)
    (h : ∀ j : ℕ, ((s.filter (fun e => j ≤ r e)).card : ℝ) ≤ K * decay a j) :
    ∑ e ∈ s, rankWeight c (r e) ≤
      K * (exp (2*c+(a-c)*log 2) * (1 / (1-exp (-(a-c)*log 2)))) := by
  have hu : exp (-(a-c)*log 2) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ha))
      (log_pos (by norm_num)))
  rw [finite_summation s r]
  calc
    _ ≤ ∑ j ∈ range (s.sup r + 1), K * (exp (2*c+(a-c)*log 2) *
        exp (-(a-c)*log 2) ^ j) := by
      refine sum_le_sum fun j _ => ?_
      have hg (i : ℕ) : 0 ≤ rankWeight c i := (exp_pos _).le
      have h₁ := mul_le_mul (deltaBound hg j) (h j) (by positivity) (hg j)
      rw [mul_left_comm] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (momentDecay hc ha j) hK.le)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (geometricBound (exp_pos _).le hu _) (exp_pos _).le) hK.le

noncomputable def exponentialMean (s : Finset ℕ) (r : ℕ → ℕ) (c : ℝ) :=
  avg s fun p => rankWeight c (r p)

lemma tail_card (s : Finset ℕ) (r : ℕ → ℕ) (j : ℕ) :
    tail s r j = ((s.filter fun p => j ≤ r p).card : ℝ) / s.card := by
  rw [tail,prob_eq]
  simp

theorem moment_from_tail (hc : 0 < c) (ha : c < a)
    {K : ℝ} (hK : 0 < K) {s : Finset ℕ} (hs : s.Nonempty)
    (h : ∀ R : ℝ, 0 ≤ R → tail s r R ≤ K * decay a R) :
    exponentialMean s r c ≤ K * (exp (2*c+(a-c)*log 2) * (1 / (1-exp (-(a-c)*log 2)))) := by
  have n : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [exponentialMean,avg,div_le_iff₀ n,mul_right_comm]
  apply sumFromTail (mul_pos hK n) hc ha
  intro j
  have q := h j (Nat.cast_nonneg _)
  rw [tail_card,div_le_iff₀ n,mul_right_comm] at q
  exact q

theorem uniform_moment {P : Params} (hc : 0 < c) (h : c < P.exponent) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧ exponentialMean w.sample E.rank c ≤ C := by
  obtain ⟨b,ha,hb⟩ := exists_between h
  obtain ⟨K,t,p,g⟩ := uniform_tail (hc.trans ha) hb
  have u : exp (-(b-c)*log 2) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ha))
      (log_pos (by norm_num)))
  refine ⟨K * (exp (2*c+(b-c)*log 2) * (1 / (1-exp (-(b-c)*log 2)))),t,?_,?_⟩
  · have z := sub_pos.mpr u
    positivity
  intro w hw E hE
  obtain ⟨hs,j⟩ := g w hw E hE
  exact ⟨hs,moment_from_tail hc ha p hs j⟩

end Twist
