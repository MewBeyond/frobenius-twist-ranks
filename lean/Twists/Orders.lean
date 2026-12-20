import Twists.Regime

open Real Finset

namespace Twist
namespace Band

variable {P : Params} {T R L : ℝ} {j : ℕ}

lemma support_slack (hl : 8 ≤ L) (j : ℕ) :
    (1+((j : ℝ)-4)/L)*(1-(j : ℝ)/L) ≤ 1-3/L := by
  have pl : 0 < L := by linarith only [hl]
  field_simp
  linarith only [hl,sq_nonneg ((j : ℝ)-2)]

lemma base_slack (P : Params) (hl : 8 ≤ L) :
    P.exponent*(P.d+4/L)*(1-3/L) ≤ P.sigma*(1-1/L) := by
  have d := P.d_pos
  have l : 0 < L := by linarith only [hl]
  have a : P.exponent * (P.d+4/L) ≤ P.sigma*(1+2/L) := by
    unfold Params.exponent
    rw [div_mul_eq_mul_div, div_le_iff₀ d, mul_assoc P.sigma]
    apply mul_le_mul_of_nonneg_left _ P.sigma_pos.le
    field_simp
    linarith only [P.d_two]
  have h : 0 ≤ 1-3/L := sub_nonneg.mpr ((div_le_one l).mpr (by linarith only [hl]))
  apply (mul_le_mul_of_nonneg_right a h).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ P.sigma_pos.le
  field_simp
  linarith

namespace Regime

variable (r : Regime P T R L)
include r

lemma order_bound (j : ℕ) : (order P R L j : ℝ) ≤
    P.exponent*R*(1+((j : ℝ)-4)/L) := by
  refine Nat.floor_le (mul_nonneg (mul_pos P.exponent_pos r.r_pos).le ?_)
  rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ r.l_pos]
  linarith only [r.large,Nat.cast_nonneg (α := ℝ) j]

lemma twice_order (hj : j ∈ indices L) :
    (order P R L j : ℝ) ≤ 2*P.exponent*R := by
  have g : ((j : ℝ)-4)/L ≤ 1 := (div_le_one r.l_pos).mpr
    (by linarith only [(mem_indices r.l_pos.le).mp hj])
  linarith only [r.order_bound j,
    mul_le_mul_of_nonneg_left g (mul_pos P.exponent_pos r.r_pos).le]

lemma order_le (hj : j ∈ indices L) : (order P R L j : ℝ) ≤ R := by
  linarith only [r.twice_order hj,r.r_pos,
    mul_le_mul_of_nonneg_right (exponent_ceiling P) r.r_pos.le]

lemma budget (hj : j ∈ indices L) :
    (order P R L j : ℝ)*top (width P T R L) L j ≤ P.sigma*(1-1/L)*T := by
  have pl := r.l_pos
  have d := P.d_pos
  have p := P.exponent_pos
  have t := r.t_pos
  have a := mul_le_mul_of_nonneg_right (r.order_bound j)
    (top_nonneg (pl.trans_le r.enough) pl hj)
  apply a.trans
  calc
    _ = P.exponent*(P.d+4/L) *
        ((1+((j : ℝ)-4)/L)*(1-(j : ℝ)/L))*T := by
      rw [top]
      linear_combination
        P.exponent * (1+((j : ℝ)-4)/L) * (1-(j : ℝ)/L) * r.support_eq
    _ ≤ P.exponent*(P.d+4/L)*(1-3/L)*T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (support_slack r.large j) (by positivity)) t.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (base_slack P r.large) t.le

lemma limit (hj : j ∈ indices L) :
    (2*(order P R L j : ℝ))*top (width P T R L) L j ≤ T := by
  have m : P.sigma*(1-1/L)*T ≤ P.sigma*T :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right P.sigma_pos.le
      (sub_le_self _ (div_nonneg zero_le_one r.l_pos.le))) r.t_pos.le
  linarith only [m,r.budget hj,mul_le_mul_of_nonneg_right P.sigma_half r.t_pos.le]

lemma absorbs (hj : j ∈ indices L) :
    P.bias T * exp ((order P R L j : ℝ)*top (width P T R L) L j) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (r.budget hj)) (P.bias_pos T).le).trans r.decay

end Regime
end Band
end Twist
