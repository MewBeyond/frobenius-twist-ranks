import Twists.Count
import Twists.Average

open Finset Real

namespace Twist

noncomputable def fibre (s : Finset ℕ) (χ : ℕ → ℝ) (e : ℝ) :=
  s.filter fun p => χ p = e

variable {s : Finset ℕ} {χ : ℕ → ℝ} {T H δ E : ℝ}

theorem signed_log (hχ : ∀ p ∈ s, χ p = 1 ∨ χ p = -1) (i : ℕ) :
    prefixSum s (fun p => χ p * log p) i =
      logCount (fibre s χ 1) i - logCount (fibre s χ (-1)) i := by
  unfold prefixSum logCount fibre
  rw [filter_filter,filter_filter,sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rcases hχ j hj with h|h <;> by_cases h' : j ≤ i <;> norm_num [h,h']

theorem signed_cancel (hχ : ∀ p ∈ s, χ p = 1 ∨ χ p = -1)
    (hp : PrefixCounts (fibre s χ 1) T H (δ/2) E)
    (hn : PrefixCounts (fibre s χ (-1)) T H (δ/2) E)
    (hw : InWindow s (exp T) H) (i : ℕ) (hi : i ∈ s) :
    |prefixSum s (fun p => χ p * log p) i| ≤ δ*E := by
  obtain ⟨_,h₁,h₂⟩ := hw i hi
  have step (v : ℝ) (b : PrefixCounts (fibre s χ v) T H (δ/2) E) :
      |logCount (fibre s χ v) i - (δ/2)*(i-exp T)| ≤ δ/2*E := by
    simpa only [add_sub_cancel] using b (i-exp T) (by linarith) (by linarith)
  rw [signed_log hχ,abs_le]
  have a := abs_le.mp (step _ hp)
  have b := abs_le.mp (step _ hn)
  constructor <;> linarith only [a,b]

theorem signed_count (hχ : ∀ p ∈ s, χ p = 1 ∨ χ p = -1)
    (hp : PrefixCounts (fibre s χ 1) T H (δ/2) E)
    (hn : PrefixCounts (fibre s χ (-1)) T H (δ/2) E)
    (hw : InWindow s (exp T) H) (ht : 1 ≤ T) (hh : H ≤ exp T)
    (hd : 0 ≤ δ) (he : 0 ≤ E) :
    |∑ p ∈ s, χ p| ≤ δ*E*(1/T) := by
  have pt : 0 < T := by linarith
  have pl (i : ℕ) (hi : i ∈ s) := pt.trans_le (hw.logs ht hh hi).1
  have e : (∑ i ∈ s, χ i) = ∑ i ∈ s, χ i * log i * (1/log i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [one_div,mul_assoc,mul_inv_cancel₀ (pl i hi).ne',mul_one]
  rw [e]
  refine abel_constant (mul_nonneg hd he) (by positivity) ?_ ?_
    (signed_cancel hχ hp hn hw)
  · intro i hi j _ hij
    exact one_div_le_one_div_of_le (pl i hi) (log_le_log
      (by exact_mod_cast (hw i hi).1.pos) (by exact_mod_cast hij))
  · intro i hi
    exact ⟨one_div_nonneg.mpr (pl i hi).le,one_div_le_one_div_of_le pt (hw.logs ht hh hi).1⟩

theorem signed_average (sz : Size s T H δ) (ht : 1 ≤ T) (hp : 0 < H)
    (he : 0 ≤ E) (h : |∑ p ∈ s, χ p| ≤ δ*E*(1/T)) :
    |avg s χ| ≤ 4*E/H := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr sz.pos
  have pt : 0 < T := by linarith
  rw [avg,abs_div,abs_of_pos hc]
  refine (div_le_div_of_nonneg_right h hc.le).trans ?_
  rw [div_le_div_iff₀ hc hp, ← mul_div_assoc, div_mul_eq_mul_div,div_le_iff₀ pt]
  linarith only [mul_le_mul_of_nonneg_right sz.lower he]

end Twist
