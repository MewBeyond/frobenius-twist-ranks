import Twists.PrimeSums

open Real Finset

namespace Twist

lemma above_root {y x : ℝ} (hy : 1 ≤ y) (h : y ≤ x) :
    log x / √x ≤ (log y + 2) / √y := by
  have py : 0 < y := by linarith
  have px := py.trans_le h
  have sy := sqrt_pos_of_pos py
  have sx := sqrt_pos_of_pos px
  have b := log_le_sub_one_of_pos (div_pos sx sy)
  rw [log_div sx.ne' sy.ne', log_sqrt px.le, log_sqrt py.le] at b
  have a : log x - log y ≤ 2 * (√x / √y) := by linarith
  rw [← mul_div_assoc, le_div_iff₀ sy] at a
  rw [div_le_div_iff₀ sx sy]
  linarith only [a,mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (Real.log_nonneg hy)]

/-- A bound for any set of at most M prime coordinates without any
restriction on the size of its largest prime. -/
theorem deletion {s : Finset ℕ} {M : ℝ} (hp : ∀ p ∈ s, Nat.Prime p)
    (hM : 1 ≤ M) (hc : (s.card : ℝ) ≤ M) :
    ∑ p ∈ s, log p / √p ≤ 26 * √(M * (1+log M)) := by
  let y := M * (1 + log M)
  have pm : 0 < M := by linarith
  have hm := log_nonneg hM
  have hy : 1 ≤ y := one_le_mul_of_one_le_of_one_le hM (by linarith)
  have py : 0 < y := by linarith
  have b : log y ≤ 2 * log M := by
    unfold y
    rw [log_mul pm.ne' (by positivity)]
    linarith [log_le_sub_one_of_pos (show 0 < 1 + log M by linarith)]
  have sm := (primeSums (S := s.filter fun p => (p : ℝ) ≤ y) hy fun p h =>
    ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2⟩).2
  let U := s.filter fun p : ℕ => ¬(p : ℝ) ≤ y
  have cu : (U.card : ℝ) ≤ M := le_trans (Nat.cast_le.mpr (show U.card ≤ s.card from card_filter_le _ _)) hc
  have tail : ∑ p ∈ U, log p / √p ≤ 2 * √y := by
    calc
      _ ≤ ∑ _ ∈ U, (log y + 2)/√y := sum_le_sum fun _ h =>
        above_root hy (le_of_not_ge (mem_filter.mp h).2)
      _ = U.card * ((log y + 2) / √y) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M * ((log y + 2) / √y) :=
        mul_le_mul_of_nonneg_right cu (by have := log_nonneg hy; positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (sqrt_pos_of_pos py), mul_assoc,
          Real.mul_self_sqrt py.le]
        unfold y
        nlinarith only [mul_le_mul_of_nonneg_left b pm.le]
  rw [← sum_filter_add_sum_filter_not s (fun p => (p : ℝ) ≤ y)]
  exact (add_le_add sm tail).trans (by unfold y; linarith)

lemma pivots_log {D : Finset ℕ} {n : ℕ} (h : 2 ^ D.card ≤ n) :
    (D.card : ℝ) ≤ 2 * log n := by
  have e := log_le_log (show (0 : ℝ) < 2 ^ D.card by positivity)
    (show (2 : ℝ) ^ D.card ≤ n by exact_mod_cast h)
  rw [log_pow] at e
  linarith only [e,mul_le_mul_of_nonneg_left logTwoLower (Nat.cast_nonneg D.card)]

end Twist
