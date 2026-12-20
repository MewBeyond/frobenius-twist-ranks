import Twists.Bands
import Twists.Choice

open Real Finset

namespace Twist
namespace Band

noncomputable def width (P : Params) (T R L : ℝ) := (P.d+4/L)*T/R
noncomputable def order (P : Params) (R L : ℝ) (j : ℕ) :=
  ⌊P.exponent*R*(1+((j : ℝ)-4)/L)⌋₊
noncomputable def base (P : Params) := 40000*(P.d+4)^2
noncomputable def ratio (P : Params) (R L : ℝ) (j : ℕ) :=
  base P * (j+1 : ℝ)^6 / (R*L)

/-- Finite parameter range, derived for every sufficiently large
nonempty high-rank event. Here L is the logarithm of R. -/
structure Regime (P : Params) (T R L : ℝ) : Prop where
  large : 8 ≤ L
  logs : log R = L
  cube : L^3 ≤ R
  fit : (P.d+4)*L ≤ R
  rt : R ≤ T
  short : R*L ≤ P.d*T
  error : P.rough*loss T ≤ T/L
  decay : P.bias T * exp (P.sigma*(1-1/L)*T) ≤ 1

lemma exponent_ceiling (P : Params) : P.exponent ≤ 1/4 := by
  rw [Params.exponent,div_le_iff₀ P.d_pos]
  linarith only [P.sigma_half,P.d_two]

lemma base_one (P : Params) : 1 ≤ base P := by
  unfold base
  nlinarith only [P.d_two,sq_nonneg P.d]

namespace Regime

variable {P : Params} {T R L : ℝ} (r : Regime P T R L)

include r

lemma l_one : 1 < L := by linarith only [r.large]
lemma l_pos : 0 < L := zero_lt_one.trans r.l_one
lemma l_le : L ≤ R := by
  have u := r.l_one
  have a : 1 ≤ L^2 := one_le_pow₀ u.le
  linarith only [r.cube,le_mul_of_one_le_right r.l_pos.le a]
lemma r_pos : 0 < R := r.l_pos.trans_le r.l_le
lemma t_pos : 0 < T := r.r_pos.trans_le r.rt

lemma support_eq : width P T R L * R = (P.d+4/L)*T := div_mul_cancel₀ _ r.r_pos.ne'

lemma support_upper : width P T R L ≤ (P.d+4)*T/R := by
  unfold width
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add_left (div_le_self (by norm_num : (0 : ℝ) ≤ 4) r.l_one.le) _) r.t_pos.le) r.r_pos.le

lemma enough : L ≤ width P T R L := by
  apply le_of_mul_le_mul_right _ r.r_pos
  rw [r.support_eq,mul_comm L,add_mul]
  exact r.short.trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by norm_num) r.l_pos.le) r.t_pos.le))

lemma small : width P T R L ≤ T/L := by
  apply r.support_upper.trans
  rw [div_le_div_iff₀ r.r_pos r.l_pos]
  linarith only [mul_le_mul_of_nonneg_left r.fit r.t_pos.le]

lemma before : width P T R L < T := r.small.trans_lt (div_lt_self r.t_pos r.l_one)

end Regime
end Band
end Twist
