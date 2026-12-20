import Twists.PieceMoment
import Twists.Normalize
import Twists.Grow

open Finset Real

namespace Twist
namespace Band

noncomputable def bound (P : Params) (R L : ℝ) (j : ℕ) :=
  2 * (ratio P R L j)^(order P R L j)

namespace Regime

variable {P : Params} {w : Window} {E : Curve} {R L : ℝ} (r : Regime P w.T R L)

include r

lemma detects (h : Core P w E) {D : Finset ℕ} (hd : Selected P w (width P w.T R L) D)
    {p : ℕ} (hp : p ∈ w.sample) (he : R ≤ E.rank p) :
    w.T/L ≤ |linearScore w E (width P w.T R L) D p| := by
  have b := rough_rank h.data h.localData h.formula
    (r.l_one.le.trans r.enough) r.before hd hp
  have u := mul_le_mul_of_nonneg_left he (r.l_pos.le.trans r.enough)
  rw [r.support_eq,mul_comm _ (E.rank p : ℝ),add_mul,
    show (4/L)*w.T = 4*(w.T/L) by ring] at u
  linarith only [b,u,r.small,r.error]

lemma price (h : Core P w E) (hs : w.sample.Nonempty)
    {D : Finset ℕ} (hd : Common P w (width P w.T R L) D) {j : ℕ} (hj : j ∈ indices L) :
    prob w.sample (fun p => threshold w.T L j ≤ |piece w E (width P w.T R L) L D j p|)
      ≤ bound P R L j := by
  have a := local_moment h hs r.l_one.le r.enough r.before.le hd hj (r.limit hj) (r.absorbs hj)
  have t := threshold_pos r.t_pos r.l_pos j
  have l := r.l_pos
  apply le_of_mul_le_mul_right _ (pow_pos t (2*order P R L j))
  refine ((even_markov t.le (fun _ _ x => x) _).trans a).trans ?_
  rw [bound,pow_mul,mul_assoc 2 ((ratio P R L j)^_),← mul_pow,two_mul ((_ * _) ^ _)]
  exact add_le_add (pow_le_pow_left₀ (by positivity) (r.control_variance hj) _)
    (pow_le_pow_left₀ (sq_nonneg _) (r.control_mass j) _)

theorem cover (h : Core P w E) (hb : P.bias w.T ≤ 1) :
    tail w.sample E.rank R ≤ ∑ j ∈ indices L, bound P R L j := by
  have s := (h.data.size h.smooth hb).pos
  have a := r.l_pos.trans_le r.enough
  obtain ⟨D,hd,hc⟩ := common_selection h hb a.le
  refine (probability_cover (I := indices L)
    (B := fun j p => threshold w.T L j ≤ |piece w E (width P w.T R L) L D j p|)
    ?_).trans (sum_le_sum fun _ hj => r.price h s hc hj)
  intro p hp he
  exact large_part (retained_good w _ D) a r.l_pos r.t_pos (r.detects h hd hp he)

end Regime
end Band
end Twist
