import Twists.RankRate

open Real Finset Filter

namespace Twist
namespace Precise

variable {P : Params} {w : Window}

lemma loss_mono {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) : loss x ≤ loss y :=
  sqrt_le_sqrt (mul_le_mul hy
    (add_le_add_left (log_le_log (zero_lt_one.trans_le hx) hy) _)
    (add_nonneg zero_le_one (log_nonneg hx)) (zero_le_one.trans (hx.trans hy)))

lemma loss_le {x : ℝ} (h : 1 ≤ x) : loss x ≤ x := by
  have p := zero_lt_one.trans_le h
  unfold loss
  rw [sqrt_le_iff]
  refine ⟨p.le,?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by linarith only [log_le_sub_one_of_pos p]) p.le

lemma general_size (h : Window.Admissible P w) :
    noise w ≤ (3+P.level+P.pivotCap)*loss w.T := by
  have a : coordinates w ≤ (1+P.pivotCap)*w.T := by
    unfold coordinates
    linarith only [h.degree,h.time]
  have b : 1 ≤ 1+P.pivotCap := by linarith only [P.pivot_one]
  have c := (loss_mono (coordinates_one w) a).trans (loss_mul h.time b)
  unfold noise
  linarith only [log_le_loss h.time,level_loss h,c]

lemma small_degree (h : Window.Admissible P w) (hl : P.lam = 0) :
    coordinates w ≤ (1+2*P.extra+2*P.B)*(1+log w.T) := by
  have d : (w.chosen.degree : ℝ) ≤ P.budget w.T :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h.time).trans
      (h.selected.degree_le.trans h.chosen_cost)
  have g := log_le_log (show (0:ℝ) < w.chosen.degree by exact_mod_cast h.selected.positive) d
  have z := zero_lt_one.trans_le P.extra_one
  unfold Params.budget Params.scale at g
  rw [log_mul z.ne' (exp_pos _).ne',log_exp,hl,zero_mul,zero_add] at g
  unfold coordinates
  have l := log_nonneg h.time
  linarith only [g,log_le_sub_one_of_pos z,P.hb,l,mul_nonneg z.le l]

noncomputable def smallFactor (P : Params) := 2+P.K+2*P.extra+2*P.B

lemma smallFactor_pos (P : Params) : 0 < smallFactor P := by
  unfold smallFactor
  linarith only [P.hc,P.hb,P.extra_one]

/-- The field need only have the degree and discriminant budget at
lambda zero. It can still vary with X. -/
lemma small_size (h : Window.Admissible P w) (hk : P.kappa = 0) (hl : P.lam = 0) :
    noise w ≤ smallFactor P*(1+log w.T) := by
  have a := (loss_le (coordinates_one w)).trans (small_degree h hl)
  have b : 1+log w.N ≤ P.K := by
    have e := h.log_level
    rw [hk,zero_mul] at e
    linarith only [e,log_le_sub_one_of_pos P.K_pos]
  have c : √(1+log w.N) ≤ P.K :=
    sqrt_le_iff.mpr ⟨P.K_pos.le,b.trans (by rw [sq]; exact le_mul_of_one_le_right P.K_pos.le P.hc)⟩
  unfold noise smallFactor
  linarith only [a,c,mul_nonneg P.K_pos.le (log_nonneg h.time)]

lemma time_rate {T : ℝ} (ht : 0 < T) : loss T / T = √((1+log T)/T) := by
  unfold loss
  rw [show T*(1+log T) = T^2*((1+log T)/T) by field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le,mul_div_cancel_left₀ _ ht.ne']

end Precise
end Twist
