import Twists.Bumps

open Finset Real

namespace Twist

variable {s : Finset ℕ} {ψ : ℝ → ℝ} {X H δ E h : ℝ}

theorem SmoothBound.telescope (b : SmoothBound s ψ X H δ E)
    (hh : h ≤ H) (j : ℕ) (hj : 1 ≤ h / 2^j) :
    |smoothed s ψ X h (h/2^j) - δ * (h-(h/2^j)/2)| ≤ (1+2*j)*E := by
  induction j with
  | zero =>
    simp only [pow_zero,div_one] at hj
    rw [pow_zero,div_one,initial_sum _ _ _ _ (by linarith),
      show h-h/2 = h*(1/2) by ring]
    simpa using b _ _ (Or.inl ⟨rfl,rfl⟩) X h le_rfl hj (by linarith)
  | succ j ih =>
    rw [pow_succ, ← div_div] at hj
    let y := h/2^j
    have y1 : 1 ≤ y := by change 1 ≤ y/2 at hj; linarith
    have ph : 0 < h := pos_of_mul_pos_left (show 0 < h*(2^j)⁻¹ by
      rw [← div_eq_mul_inv]; exact lt_of_lt_of_le zero_lt_one y1) (by positivity)
    have yh : y ≤ h := div_le_self ph.le (one_le_pow₀ (by norm_num))
    have l := b (bump ψ) (1/8) (Or.inr (Or.inl ⟨rfl,rfl⟩))
      X y le_rfl y1 (by linarith)
    have r := b (mirror ψ) (1/8) (Or.inr (Or.inr ⟨rfl,rfl⟩))
      (X+h-y) y (by linarith) y1 (by linarith)
    specialize ih y1
    change |smoothed s ψ X h y - δ*(h-y/2)| ≤ _ at ih
    rw [pow_succ, ← div_div]
    change |smoothed s ψ X h (y/2) - δ*(h-y/2/2)| ≤ _
    rw [halve_sum _ _ _ _ _ (by linarith)]
    push_cast
    rw [abs_le] at l r ih ⊢
    constructor <;> linarith

theorem dyadic_index (hh : 1 ≤ h) (hhX : h ≤ X) :
    ∃ j : ℕ, 1 ≤ h/2^j ∧ h/2^j < 2 ∧ h/2^j ≤ h ∧ (j : ℝ) ≤ 2 * log X := by
  obtain ⟨j,hj,h'⟩ := exists_nat_pow_near hh (by norm_num : (1 : ℝ) < 2)
  rw [pow_succ, mul_comm] at h'
  have a := log_le_log (by positivity) (hj.trans hhX)
  rw [log_pow] at a
  exact ⟨j,(one_le_div (by positivity)).mpr hj,(div_lt_iff₀ (by positivity)).mpr h',
    div_le_self (by linarith) (one_le_pow₀ (by norm_num)),
    by linarith only [a,mul_le_mul_of_nonneg_left logTwoLower (Nat.cast_nonneg j)]⟩

end Twist
