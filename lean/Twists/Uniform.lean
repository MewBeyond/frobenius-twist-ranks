import Twists.Window

open Finset Real

namespace Twist
namespace Window

variable {P : Params} {w : Window}

/-- A pair of conjugacy classes over one class and the prime-by-prime
Frobenius interpretation of the two restrictions. -/
def Splits (w : Window) (a : ℕ) (χ : ℕ → ℝ) : Prop :=
  ∀ e, e = 1 ∨ e = -1 → ∃ M, w.fields M ∧ Regular M w.T w.H ∧
    Lift w.chosen M w.N a χ e

namespace Admissible

lemma relative (h : Admissible P w) :
    4*P.width w.T/w.H ≤ P.bias w.T := by
  rw [← P.bias_identity h.time]
  exact div_le_div_of_nonneg_left (by have := P.width_pos h.time; positivity)
    (exp_pos _) h.lower

theorem size (h : Admissible P w) (r : Chebotarev P w) (hb : P.bias w.T ≤ 1) :
    Size w.sample w.T w.H w.chosen.density := by
  have e := (div_le_iff₀ h.h_pos).mp (h.relative.trans hb)
  exact (h.count r).size h.good_window h.time h.upper h.selected.density_pos h.h_pos
    (by linarith only [e,P.width_pos h.time])

theorem character (h : Admissible P w) (r : Chebotarev P w) (hb : P.bias w.T ≤ 1)
    {a : ℕ} {χ : ℕ → ℝ} (hχ : ∀ i ∈ w.sample, χ i = 1 ∨ χ i = -1)
    (ha : 0 < a) (hx : (a : ℝ) ≤ exp w.T) (s : Splits w a χ) :
    |avg w.sample χ| ≤ P.bias w.T := by
  apply le_trans _ h.relative
  apply signed_average (h.size r hb) h.time h.h_pos (P.width_pos h.time).le
  obtain ⟨ψ,c,b⟩ := r
  have get (e : ℝ) (he : e = 1 ∨ e = -1) :
      PrefixCounts (fibre w.sample χ e) w.T w.H (w.chosen.density / 2) (P.width w.T) := by
    obtain ⟨M,hm,reg,eq⟩ := s e he
    exact eq.counts h.selected reg h.time h.upper P.K_pos.le c (b M hm)
      h.conductor P.level_pos.le h.log_bad ha hx h.enlarged
  exact signed_count hχ (get _ (Or.inl rfl)) (get _ (Or.inr rfl)) h.good_window
    h.time h.upper h.selected.density_pos.le (P.width_pos h.time).le

end Admissible

end Window
end Twist
