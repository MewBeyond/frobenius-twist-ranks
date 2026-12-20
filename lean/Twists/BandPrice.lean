import Twists.BandDetect
import Twists.BandLog

open Finset Real

namespace Twist
namespace Band

noncomputable def edge (P : Params) (K R : ℝ) :=
  exp (K*R - P.exponent*R*(log R + log (log R)))

variable {P : Params} {w : Window} {E : Curve} {R L : ℝ}

theorem Regime.summed (r : Regime P w.T R L) (h : Core P w E)
    (hb : P.bias w.T ≤ 1) : tail w.sample E.rank R ≤ edge P (charge P+2) R := by
  have a : 2*((indices L).card : ℝ) ≤ exp (2*R) := by
    rw [indices,card_range,Nat.cast_succ]
    linarith only [Nat.floor_le r.l_pos.le,log_le_sub_one_of_pos r.r_pos,r.logs,
      add_one_le_exp (2*R)]
  have q : ∀ j ∈ indices L, bound P R L j ≤ 2*exp (charge P*R-P.exponent*R*(L+log L)) :=
    fun _ hj => mul_le_mul_of_nonneg_left (r.power_price hj) (by norm_num)
  refine ((r.cover h hb).trans (sum_le_sum q)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ 2,edge,r.logs]
  refine (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

lemma edge_mono {K K' : ℝ} (h : K ≤ K') (hr : 0 ≤ R) :
    edge P K R ≤ edge P K' R :=
  exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_right h hr) _)

lemma edge_one {U K : ℝ} (h : 2*P.exponent*U ≤ K) (hr : 2 ≤ R) (hu : R ≤ U) :
    1 ≤ edge P K R := by
  have p : 1 < R := by linarith only [hr]
  have r := zero_lt_one.trans p
  have e : log R + log (log R) ≤ 2*U := by
    linarith only [log_le_sub_one_of_pos r,log_le_sub_one_of_pos (log_pos p),hu]
  rw [edge,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left e (mul_pos P.exponent_pos r).le,
    mul_le_mul_of_nonneg_right h r.le]

end Band
end Twist
