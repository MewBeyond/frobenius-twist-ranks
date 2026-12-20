import Twists.Parameters
import Twists.Deletion

open Finset Real

namespace Twist

/-- The class before an optional root restriction, the resulting class
and the family of genuine classes available for further lifts. -/
structure Window where
  T : ℝ
  H : ℝ
  N : ℕ
  original : Cell
  chosen : Cell
  fields : Cell → Prop

namespace Window

def sample (w : Window) := w.chosen.sample w.N

structure Admissible (P : Params) (w : Window) : Prop where
  time : 1 ≤ w.T
  lower : exp (P.theta*w.T) ≤ w.H
  upper : w.H ≤ exp w.T
  conductor : 0 < w.N
  level : (w.N : ℝ) ≤ P.K * exp (P.kappa*w.T)
  budget : w.original.cost w.T ≤ P.K * P.scale w.T
  regular : Regular w.original w.T w.H
  selected : Regular w.chosen w.T w.H
  step : Step w.original w.chosen w.N
  genuine : w.fields w.chosen

/-- The only distributional input. The cutoff and the constant are shared. -/
def Chebotarev (P : Params) (w : Window) : Prop :=
  ∃ ψ, Cut ψ ∧ ∀ M, w.fields M → SmoothR M ψ w.T w.H P.K

variable {P : Params} {w : Window}

namespace Admissible

lemma t_pos (h : Admissible P w) : 0 < w.T := zero_lt_one.trans_le h.time
lemma h_pos (h : Admissible P w) : 0 < w.H := (exp_pos _).trans_le h.lower

lemma log_level (h : Admissible P w) :
    log w.N ≤ log P.K + P.kappa * w.T := by
  have z := log_le_log (show (0 : ℝ) < w.N by exact_mod_cast h.conductor) h.level
  rwa [log_mul P.K_pos.ne' (exp_pos _).ne', log_exp] at z

lemma log_bad (h : Admissible P w) :
    log (2 * (w.N : ℝ)) ≤ P.level * w.T := by
  rw [log_mul (by norm_num) (by exact_mod_cast h.conductor.ne')]
  unfold Params.level
  linarith only [logTwoUpper,h.log_level,log_le_sub_one_of_pos P.K_pos,
    h.time, P.K_pos, le_mul_of_one_le_right P.K_pos.le h.time]

lemma enlarged (h : Admissible P w) :
    6*w.chosen.cost w.T ≤ P.budget w.T := by
  have h₀ : log w.N ≤ P.level*w.T := by
    refine le_trans ?_ h.log_bad
    exact log_le_log (by exact_mod_cast h.conductor)
      (by have : (0 : ℝ) ≤ w.N := Nat.cast_nonneg _; linarith)
  have g := h.step.cost h.regular h.selected h.time h.conductor P.level_pos.le h₀
  unfold Params.budget Params.extra
  linarith only [g,mul_le_mul_of_nonneg_left h.budget
    (show 0 ≤ 5+P.level by linarith only [P.level_one])]

lemma chosen_cost (h : Admissible P w) : w.chosen.cost w.T ≤ P.budget w.T := by
  linarith only [h.enlarged,h.selected.time_le h.t_pos.le,h.time]

lemma degree (h : Admissible P w) :
    2 * log w.chosen.degree ≤ P.pivotCap*w.T := by
  have d : (w.chosen.degree : ℝ) ≤ P.budget w.T :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h.time).trans
      (h.selected.degree_le.trans h.chosen_cost)
  have g := log_le_log (show (0 : ℝ) < w.chosen.degree by exact_mod_cast h.selected.positive) d
  have z := zero_lt_one.trans_le P.extra_one
  unfold Params.budget Params.scale at g
  rw [log_mul z.ne' (exp_pos _).ne',log_exp] at g
  unfold Params.pivotCap
  linarith only [g,le_mul_of_one_le_right z.le h.time,log_le_sub_one_of_pos z,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h.t_pos)
      (show 0 ≤ P.B by linarith only [P.hb]),P.hb]

lemma good_window (h : Admissible P w) : InWindow w.sample (exp w.T) w.H :=
  h.selected.sample _

lemma count (h : Admissible P w) (r : Chebotarev P w) :
    PrefixCounts w.sample w.T w.H w.chosen.density (P.width w.T) := by
  obtain ⟨ψ,c,b⟩ := r
  exact class_counts h.selected (b _ h.genuine) c h.time h.upper P.K_pos.le
    h.conductor P.level_pos.le h.log_bad h.chosen_cost

end Admissible

end Window

end Twist
