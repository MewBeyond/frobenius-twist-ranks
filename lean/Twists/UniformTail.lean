import Twists.DecayRate
import Twists.Grow
import Twists.Mestre

open Real Filter Finset

namespace Twist

variable {P : Params} {b : ℝ}

theorem Choice.uniform (a : Choice P b) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧ ∀ R : ℝ, 0 ≤ R → tail w.sample E.rank R ≤ C * decay b R := by
  obtain ⟨t,f⟩ := rank_cutoff P
  obtain ⟨t',g⟩ := eventually_atTop.mp (P.bias_small.and
    ((scaled_loss_small P.rough_pos a.gap_pos).and (P.shift_small a.room)))
  obtain ⟨U,v⟩ := eventually_atTop.mp (a.power_estimate.and
    ((eventually_gt_atTop a.A).and (eventually_ge_atTop (a.A/a.gap))))
  let C := max 2 (exp (b*U^2))
  have pc : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  refine ⟨C,max t t',pc,?_⟩
  intro w hw E h
  obtain ⟨ht,ht'⟩ := max_le_iff.mp hw
  obtain ⟨hb,hs,hf⟩ := g w.T ht'
  have sz := (h.data.size h.smooth hb).pos
  refine ⟨sz,?_⟩
  intro R hr
  have pd : 0 < decay b R := exp_pos _
  rcases le_total R U with small|large
  · exact (prob_unit sz _).trans ((bounded_decay a.target hr small).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) pd.le))
  rcases le_or_gt R w.T with mid|big
  · obtain ⟨rate,u,gap⟩ := v R large
    apply (a.large_rank h u gap mid hb hs hf).trans
    exact (mul_le_mul_of_nonneg_left rate (by norm_num : (0 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) pd.le)
  · have cut := f w ht E h.data h.localData h.formula
    rw [tail,prob_none (fun p hp => ((cut p hp).trans_lt big).not_ge)]
    exact (mul_pos pc pd).le

theorem uniform_tail (hb : 0 < b) (ha : b < P.exponent) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve, Core P w E →
      w.sample.Nonempty ∧ ∀ R : ℝ, 0 ≤ R → tail w.sample E.rank R ≤ C * decay b R := by
  obtain ⟨a⟩ := choose_order hb ha
  exact a.uniform

end Twist
