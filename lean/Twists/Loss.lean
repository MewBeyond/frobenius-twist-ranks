import Twists.Window

open Real Finset

namespace Twist

noncomputable def loss (T : ℝ) := √(T * (1+log T))

variable {T C : ℝ}

lemma one_le_loss (ht : 1 ≤ T) : 1 ≤ loss T := by
  have e := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_right (log_nonneg ht))
  simpa [loss] using sqrt_le_sqrt e

lemma log_le_loss (ht : 1 ≤ T) : 1 + log T ≤ loss T := by
  have h : 0 ≤ 1 + log T := by linarith only [log_nonneg ht]
  have z : 1 + log T ≤ T := by linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le ht)]
  nth_rw 1 [← Real.sqrt_mul_self h]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right z h)

lemma root_le_loss (ht : 1 ≤ T) : √T ≤ loss T :=
  sqrt_le_sqrt (le_mul_of_one_le_right (zero_le_one.trans ht)
    (le_add_of_nonneg_right (log_nonneg ht)))

lemma loss_mul (ht : 1 ≤ T) (hc : 1 ≤ C) : loss (C*T) ≤ C * loss T := by
  have pt := zero_lt_one.trans_le ht
  have pc := zero_lt_one.trans_le hc
  have h : 1 + log (C*T) ≤ C * (1 + log T) := by
    rw [log_mul pc.ne' pt.ne']
    linarith only [log_le_sub_one_of_pos pc,le_mul_of_one_le_left (log_nonneg ht) hc]
  unfold loss
  calc
    _ ≤ √(C*T*(C*(1+log T))) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (mul_pos pc pt).le)
    _ = _ := by
      rw [show C*T*(C*(1+log T)) = C^2*(T*(1+log T)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq pc.le]

variable {P : Params} {w : Window}

lemma level_loss (h : Window.Admissible P w) :
    √(1+log w.N) ≤ (1+P.level)*loss w.T := by
  have e : 1 + log w.N ≤ (1+P.level)^2*w.T := by
    have a := log_le_log (show (0 : ℝ) < w.N by exact_mod_cast h.conductor)
      (show (w.N : ℝ) ≤ 2*w.N by linarith [Nat.cast_nonneg (α := ℝ) w.N])
    have b : 1 + P.level ≤ (1+P.level)^2 := by nlinarith [P.level_one]
    linarith only [a,h.log_bad,h.time,mul_le_mul_of_nonneg_right b h.t_pos.le]
  have l : 0 ≤ 1+P.level := by linarith only [P.level_one]
  refine (sqrt_le_sqrt e).trans ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq l]
  exact mul_le_mul_of_nonneg_left (root_le_loss h.time) l

theorem bad_loss (h : Window.Admissible P w) {s : Finset ℕ}
    (hp : ∀ i ∈ s, Nat.Prime i ∧ i ∣ w.N) :
    ∑ i ∈ s, log i / √i ≤ 25*(1+P.level)*loss w.T := by
  rw [mul_assoc]
  exact (divisorSum h.conductor hp).trans
    (mul_le_mul_of_nonneg_left (level_loss h) (by norm_num))

theorem delete_loss (h : Window.Admissible P w) {s : Finset ℕ}
    (hp : ∀ i ∈ s, Nat.Prime i) (hc : (s.card : ℝ) ≤ P.pivotCap*w.T) :
    ∑ i ∈ s, log i / √i ≤ 26*P.pivotCap*loss w.T := by
  have e := one_le_mul_of_one_le_of_one_le P.pivot_one h.time
  rw [mul_assoc]
  exact (deletion hp e hc).trans
    (mul_le_mul_of_nonneg_left (loss_mul h.time P.pivot_one) (by norm_num))

end Twist
