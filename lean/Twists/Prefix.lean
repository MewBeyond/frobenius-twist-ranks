import Twists.SmoothR

open Real Finset

namespace Twist

noncomputable def error (K L T Q : ℝ) := (20*K + 5 + L) * exp (T/2) * T * Q

def PrefixCounts (s : Finset ℕ) (T H δ E : ℝ) : Prop :=
  ∀ h, 0 ≤ h → h ≤ H →
    |logCount s (exp T+h) - δ*h| ≤ δ*E

variable {F : Cell} {T H K L Q : ℝ} {ψ : ℝ → ℝ} {N : ℕ}

lemma Regular.absorb (r : Regular F T H) (ht : 1 ≤ T) :
    T ≤ F.density * (exp (T/2)*T*F.cost T) := by
  have f : 1 ≤ exp (T/2) := Real.one_le_exp_iff.mpr (by linarith)
  have b := one_le_mul_of_one_le_of_one_le f ht
  have t := zero_le_one.trans ht
  exact (r.scaled t).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (t.trans (r.time_le t)) b) r.density_pos.le)

theorem class_counts (r : Regular F T H) (sm : SmoothR F ψ T H K) (c : Cut ψ)
    (ht : 1 ≤ T) (hh : H ≤ exp T) (hk : 0 ≤ K)
    (hn : 0 < N) (hl : 0 ≤ L) (hn' : log (2 * (N : ℝ)) ≤ L*T)
    (hc : F.cost T ≤ Q) :
    PrefixCounts (F.sample N) T H F.density (error K L T Q) := by
  intro h h₀ h₁
  have t := zero_le_one.trans ht
  have z := t.trans (r.time_le t)
  have δ := r.density_pos
  have a := smooth_to_sharp r.primes ht hh c (sm.control r ht hh hk) δ.le
    (by positivity) h₀ h₁
  have b := logCount_clean r.primes hn (exp T+h)
  rw [abs_sub_comm] at b
  have smw := abs_sub_le (logCount (clean N F.primes) (exp T+h))
    (logCount F.primes (exp T+h)) (F.density*h)
  refine smw.trans ((add_le_add (b.trans hn') a).trans ?_)
  have const : L*T + (4*T + F.density) ≤
      (5+L)*(F.density*(exp (T/2)*T*F.cost T)) := by
    have m := mul_le_mul_of_nonneg_left (r.absorb ht) (show 0 ≤ 5+L by positivity)
    linarith only [m,ht,r.density_le]
  unfold error
  calc
    _ ≤ F.density * ((20*K+5+L)*exp (T/2)*T*F.cost T) := by linarith only [const]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc (by positivity)) δ.le

end Twist
