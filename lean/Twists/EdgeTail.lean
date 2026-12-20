import Twists.BandSavings
import Twists.BandPrice
import Twists.Mestre

open Finset Real Filter

namespace Twist
namespace Band

lemma rank_scales (P : Params) :
    ∀ᶠ R : ℝ in atTop, 8 ≤ log R ∧ (log R)^3 ≤ R ∧ (P.d+4)*log R ≤ R := by
  filter_upwards [eventually_ge_atTop (exp 8),cube_small zero_lt_one,
    log_small (show 0 ≤ P.d+4 by linarith only [P.d_two]) zero_lt_one 0] with R h m n
  exact ⟨(le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h,by simpa using m,by simpa using n⟩

lemma time_scales (P : Params) :
    ∀ᶠ T : ℝ in atTop, P.bias T ≤ 1 ∧
      ∀ L : ℝ, 1 ≤ L → L ≤ log T →
        P.rough*loss T ≤ T/L ∧ P.bias T * exp (P.sigma*(1-1/L)*T) ≤ 1 := by
  filter_upwards [P.bias_small,eventually_gt_atTop 0,
    cube_small (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos P.rough_pos 2)),
    cube_small (div_pos (expense_pos P) P.sigma_pos)] with T hb ht a b
  refine ⟨hb,fun L h g => ?_⟩
  exact ⟨small_cost ht (h.trans g) (zero_lt_one.trans_le h) g a,
    small_bias (h.trans g) (zero_lt_one.trans_le h) g b⟩

/-- The two logarithms have the same coefficient. Both the support and
the moment order are chosen inside this proof. -/
theorem endpoint_tail (P : Params) :
    ∃ K T₀ : ℝ, 0 < K ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧ ∀ R : ℝ, 2 ≤ R → tail w.sample E.rank R ≤ edge P K R := by
  obtain ⟨t,f⟩ := rank_cutoff P
  obtain ⟨v,g⟩ := mestre P zero_lt_one
  obtain ⟨t',z⟩ := eventually_atTop.mp (time_scales P)
  obtain ⟨U,x⟩ := eventually_atTop.mp (rank_scales P)
  let K := max 1 (max (2*P.exponent*U) (charge P+2))
  have pm : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,max t (max v t'),pm,?_⟩
  intro w hw E h
  obtain ⟨ht,j⟩ := max_le_iff.mp hw
  obtain ⟨hv,ht'⟩ := max_le_iff.mp j
  obtain ⟨hb,law⟩ := z _ ht'
  have s := (h.data.size h.smooth hb).pos
  refine ⟨s,?_⟩
  intro R hr
  have pr : 0 < R := by linarith only [hr]
  rcases le_total R U with low|high
  · exact (prob_unit s _).trans (edge_one
      ((le_max_left _ _).trans (le_max_right _ _)) hr low)
  by_cases a : ∃ p ∈ w.sample, R ≤ E.rank p
  · obtain ⟨p,hp,he⟩ := a
    obtain ⟨l,c,i⟩ := x R high
    have rt := he.trans (f w ht E h.data h.localData h.formula p hp)
    have lt' := log_le_log pr rt
    have one : 1 ≤ log R := by linarith only [l]
    have cut := g w hv E h.data h.localData h.formula p hp
    have short : R*log R ≤ P.d*w.T :=
      (mul_le_mul he lt' (zero_le_one.trans one) (Nat.cast_nonneg _)).trans (cut.trans
        (mul_le_mul_of_nonneg_right (by linarith only [P.d_two]) h.data.t_pos.le))
    obtain ⟨cost,bias⟩ := law _ one lt'
    have r : Regime P w.T R (log R) := ⟨l,rfl,c,i,rt,short,cost,bias⟩
    exact (r.summed h hb).trans (edge_mono
      ((le_max_right _ _).trans (le_max_right _ _)) pr.le)
  push_neg at a
  rw [tail,prob_none (fun p hp => (a p hp).not_ge)]
  exact (exp_pos _).le

end Band
end Twist
