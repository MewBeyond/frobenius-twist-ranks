import Twists.Individual

open Real Filter

namespace Twist

theorem mestre (P : Params) {ε : ℝ} (he : 0 < ε) :
    ∃ T₀ : ℝ, ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve,
      Window.Admissible P w → Local w E → Explicit P w E →
      ∀ p ∈ w.sample, (E.rank p : ℝ)*log w.T ≤ (P.d/2+ε)*w.T := by
  have d := P.d_pos
  let δ := ε/(P.d+2*ε+3)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := by unfold δ; rw [div_le_iff₀ (by positivity)]; linarith only [d]
  have eq : δ*(P.d+2*ε+3) = ε := div_mul_cancel₀ _ (by positivity)
  have cmp : P.d + 3*δ ≤ (P.d/2+ε)*(2-2*δ) := by linarith only [eq,he]
  obtain ⟨T₀,g⟩ := eventually_atTop.mp
    ((length_bounds hd hd').and (scaled_loss_small P.rough_pos hd))
  refine ⟨T₀,?_⟩
  intro w hw E h e a p hp
  obtain ⟨⟨hu,hc,hl,hm⟩,hs⟩ := g w.T hw
  have ut := hc.trans_lt (mul_lt_of_lt_one_left h.t_pos (by linarith only [hd']))
  have z := individual h e a hu ut hp
  apply le_of_mul_le_mul_left _ (show 0 < 2-2*δ by linarith only [hd'])
  linarith only [z,hm,hc,hs,mul_le_mul_of_nonneg_right cmp h.t_pos.le,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (E.rank p))]

theorem rank_cutoff (P : Params) :
    ∃ T₀ : ℝ, ∀ w : Window, T₀ ≤ w.T → ∀ E : Curve,
      Window.Admissible P w → Local w E → Explicit P w E →
      ∀ p ∈ w.sample, (E.rank p : ℝ) ≤ w.T := by
  obtain ⟨t,g⟩ := mestre P zero_lt_one
  refine ⟨max t (exp (P.d/2+1)),?_⟩
  intro w hw E h e a p hp
  obtain ⟨ht,hl⟩ := max_le_iff.mp hw
  apply le_of_mul_le_mul_left _ (show 0 < P.d/2+1 by linarith only [P.d_pos])
  rw [mul_comm _ (E.rank p : ℝ)]
  exact (mul_le_mul_of_nonneg_left ((le_log_iff_exp_le h.t_pos).mpr hl)
    (Nat.cast_nonneg _)).trans (g w ht E h e a p hp)

end Twist
