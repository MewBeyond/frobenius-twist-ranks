import Twists.Dyadic
import Twists.Edges
import Twists.Indicator

open Finset Real

namespace Twist

variable {s : Finset ℕ} {ψ : ℝ → ℝ} {T H δ E h y : ℝ}

lemma InWindow.strip_sum (hs : InWindow s (exp T) H) (hT : 1 ≤ T) (hH : H ≤ exp T)
    (t : ℝ) :
    ∑ i ∈ s, strip t i * log i ≤ 2*T := by
  simpa only [strip, ite_mul, one_mul, zero_mul,sum_filter] using hs.edge hT hH t

lemma InWindow.trim (hs : InWindow s (exp T) H) (hT : 1 ≤ T) (hH : H ≤ exp T)
    (c : Cut ψ) (hy : 0 < y) (hu : y < 2) (hle : y ≤ h) :
    |logCount s (exp T+h) - smoothed s ψ (exp T) h y| ≤ 4*T := by
  unfold logCount smoothed
  rw [sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, (strip (exp T) i + strip (exp T+h-1) i) * log i := by
      refine sum_le_sum fun i hi => ?_
      have h := mul_le_mul_of_nonneg_right
        (c.residual hy hu hle (hs i hi).2.1) (logPrime (hs i hi).1)
      rw [← abs_of_nonneg (logPrime (hs i hi).1)] at h
      rw [← abs_mul, sub_mul,ite_mul,one_mul,zero_mul,abs_of_nonneg (logPrime (hs i hi).1)] at h
      exact h
    _ ≤ 4*T := by
      simp_rw [add_mul,sum_add_distrib]
      linarith only [hs.strip_sum hT hH (exp T),hs.strip_sum hT hH (exp T+h-1)]

/-- Uniform even on a prefix shorter than one, with the right endpoint included. -/
theorem smooth_to_sharp (hs : InWindow s (exp T) H) (hT : 1 ≤ T) (hH : H ≤ exp T)
    (c : Cut ψ) (b : SmoothBound s ψ (exp T) H δ E)
    (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hp : 0 ≤ h) (hh : h ≤ H) :
    |logCount s (exp T+h) - δ*h| ≤ 5*T*E + 4*T + δ := by
  by_cases u : 1 ≤ h
  · obtain ⟨j,hy,hu,hle,hj⟩ := dyadic_index u (hh.trans hH)
    rw [log_exp] at hj
    have w := hs.trim hT hH c (zero_lt_one.trans_le hy) hu hle
    have a := b.telescope hh j hy
    have e : (1+2*(j : ℝ))*E ≤ 5*T*E :=
      mul_le_mul_of_nonneg_right (by linarith) hE
    have e₁ := mul_nonneg hδ (zero_le_one.trans hy)
    have e₂ := mul_le_mul_of_nonneg_left hu.le hδ
    rw [abs_le] at a w ⊢
    constructor <;> linarith only [a,w,e,e₁,e₂,hδ]
  · have e := hs.tiny hT hH (le_of_not_ge u)
    rw [abs_le]
    have hδh := mul_le_of_le_one_right hδ (le_of_not_ge u)
    have he := mul_nonneg (show 0 ≤ 5*T by linarith) hE
    constructor <;> linarith [mul_nonneg hδ hp]

end Twist
