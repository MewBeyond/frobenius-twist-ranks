import Twists.Cancel

open Finset Real

namespace Twist

structure Step (F M : Cell) (a : ℕ) : Prop where
  degree : M.degree ≤ 2 * F.degree
  disc : M.disc ≤ F.disc ^ 2 * (4*a) ^ F.degree

variable {F M : Cell} {T H L : ℝ} {a : ℕ}

lemma Step.logarithm (s : Step F M a) (r : Regular F T H) (m : Regular M T H)
    (ha : 0 < a) :
    log (2 * (M.disc : ℝ)) ≤
      2 * log (2 * (F.disc : ℝ)) + F.degree * (log 4 + log a) := by
  have am : 0 < (a : ℝ) := by exact_mod_cast ha
  have f : 0 < (F.disc : ℝ) := by exact_mod_cast r.discriminant
  have g : 0 < (M.disc : ℝ) := by exact_mod_cast m.discriminant
  have up : (M.disc : ℝ) ≤ (F.disc : ℝ) ^ 2 * (4 * (a : ℝ)) ^ F.degree := by
    exact_mod_cast s.disc
  have h := log_le_log g up
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by norm_num) am.ne'] at h
  rw [log_mul (by norm_num) g.ne',log_mul (by norm_num) f.ne']
  push_cast at h
  linarith only [h,logTwoLower]

theorem Step.cost (s : Step F M a) (r : Regular F T H) (m : Regular M T H)
    (ht : 1 ≤ T) (ha : 0 < a) (hl : 0 ≤ L) (hb : log a ≤ L*T) :
    M.cost T ≤ (5+L)*F.cost T := by
  have la : log 4 + log a ≤ (3+L)*T := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have ld := s.logarithm r m ha
  have nd : (M.degree : ℝ) ≤ 2 * F.degree := by exact_mod_cast s.degree
  have t := zero_le_one.trans ht
  unfold Cell.cost
  linarith only [mul_le_mul_of_nonneg_left la (Nat.cast_nonneg F.degree),
    mul_le_mul_of_nonneg_right nd t,ld,r.log_disc,mul_nonneg hl r.log_disc]

/-- A sign fibre in a linearly disjoint quadratic compositum.
The restriction is an equality of prime sets, prior to applying R. -/
structure Lift (F M : Cell) (N a : ℕ) (χ : ℕ → ℝ) (e : ℝ) : Prop where
  degree : M.degree = 2 * F.degree
  classSize : M.size = F.size
  disc : M.disc ≤ F.disc^2 * (4*a)^F.degree
  primes : M.sample N = fibre (F.sample N) χ e

variable {N : ℕ} {χ : ℕ → ℝ} {e K Q : ℝ} {ψ : ℝ → ℝ}

lemma Lift.half (f : Lift F M N a χ e) : M.density = F.density / 2 := by
  unfold Cell.density
  rw [f.degree, f.classSize]
  push_cast
  ring

theorem Lift.counts (f : Lift F M N a χ e) (r : Regular F T H) (m : Regular M T H)
    (ht : 1 ≤ T) (hh : H ≤ exp T) (hk : 0 ≤ K) (c : Cut ψ) (sm : SmoothR M ψ T H K)
    (hn : 0 < N) (hl : 0 ≤ L) (hn' : log (2 * (N : ℝ)) ≤ L*T)
    (ha : 0 < a) (hax : (a : ℝ) ≤ exp T) (hQ : 6*F.cost T ≤ Q) :
    PrefixCounts (fibre (F.sample N) χ e) T H (F.density/2) (error K L T Q) := by
  have st : Step F M a := ⟨f.degree.le, f.disc⟩
  have h := log_le_log (by exact_mod_cast ha : 0 < (a : ℝ)) hax
  rw [log_exp] at h
  have hm : M.cost T ≤ Q := by
    have b := st.cost r m ht ha (by norm_num : (0 : ℝ) ≤ 1) (by simpa using h)
    linarith
  rw [← f.half, ← f.primes]
  exact class_counts m sm c ht hh hk hn hl hn' hm

end Twist
