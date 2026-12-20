import Twists.Cell

open Finset Real

namespace Twist

variable {F : Cell} {T H K : ℝ} {ψ : ℝ → ℝ}

lemma base_two (ht : 1 ≤ T) : 2 ≤ exp T := by
  linarith [Real.add_one_le_exp T]

lemma exp_root {x : ℝ} (hx : x ≤ 2*exp T) : √x ≤ 2*exp (T/2) := by
  rw [Real.exp_half]
  calc
    _ ≤ √(4 * exp T) := sqrt_le_sqrt (by linarith [exp_pos T])
    _ = _ := by rw [Real.sqrt_mul (by norm_num),show (4 : ℝ) = 2^2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

lemma log_ratio {x y : ℝ} (ht : 1 ≤ T) (hx : x ≤ 2*exp T) (hy : 1 ≤ y)
    (hl : y ≤ x) : log (x/y) ≤ 2*T := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h := log_le_log hx0 hx
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h
  rw [log_div hx0.ne' hy0.ne']
  linarith [logTwoUpper,log_nonneg hy]

lemma SmoothR.control (sm : SmoothR F ψ T H K) (hr : Regular F T H)
    (ht : 1 ≤ T) (hh : H ≤ exp T) (hK : 0 ≤ K) :
    SmoothBound F.primes ψ (exp T) H F.density
      (4*K*exp (T/2)*F.cost T*F.density) := by
  intro f c hf x y h₁ h₂ h₃
  have lx : y ≤ x := by linarith
  have hx : x ≤ 2*exp T := by linarith
  have hy : 0 < y := by linarith
  have h := sm f c hf x y ((base_two ht).trans h₁) h₁ hy lx h₃
  have δ := hr.density_pos
  have k : log (2 * (F.disc : ℝ)) + F.degree * log (x/y) ≤ 2*F.cost T := by
    unfold Cell.cost
    linarith only [hr.log_disc,
      mul_le_mul_of_nonneg_left (log_ratio ht hx h₂ lx) (Nat.cast_nonneg F.degree)]
  have u : 0 ≤ F.cost T := (zero_le_one.trans ht).trans (hr.time_le (by linarith))
  have b : |weighted F.primes f x y / F.density - y*c| ≤ 4*K*exp (T/2)*F.cost T :=
    h.trans (calc
      _ ≤ K * √x * (2*F.cost T) := mul_le_mul_of_nonneg_left k (by positivity)
      _ ≤ K * (2*exp (T/2)) * (2*F.cost T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_root hx) hK)
          (by positivity)
      _ = _ := by ring)
  have b' := mul_le_mul_of_nonneg_right b δ.le
  have e : |weighted F.primes f x y - F.density*(y*c)| =
      |weighted F.primes f x y / F.density - y*c| * F.density := by
    nth_rw 3 [← abs_of_pos δ]
    rw [← abs_mul, sub_mul,div_mul_cancel₀ _ δ.ne',mul_comm F.density]
  exact e.le.trans b'

end Twist
