import Twists.TwoRows

open Real Finset intervalIntegral

namespace Twist
namespace Turan

variable {g : ℝ → ℝ} (h : TestFunction g) {x : ℝ}

include h

lemma finite_rows (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    (m+1 : ℝ)*g x + m*g (1-x) ≤ m+1 := by
  let s := range (m+1)
  have q := h.positive (ℕ ⊕ ℕ) (s.disjSum s)
    (Sum.elim (fun i => x+i) (fun j => (j:ℝ)))
    (Sum.elim (fun _ => 1) (fun _ => -1))
  have e (i j : ℕ) : g (x+i-(x+j)) = g ((i:ℝ)-j) := by
    rw [show x+i-(x+j) = (i:ℝ)-j by ring]
  have a (i j : ℕ) : g (i-(x+j)) = g (x+j-i) := by
    rw [show i-(x+j) = -(x+j-i) by ring,h.symmetric]
  simp only [s,sum_disjSum,Sum.elim_inl,Sum.elim_inr,one_mul,neg_mul,neg_neg,e,a,
    sum_neg_distrib,sum_add_distrib,same_row h m] at q
  have b := cross h hx m
  have c := b
  rw [sum_comm] at c
  linarith only [q,b,c]

lemma reflection (hx : x ∈ Set.Icc (0:ℝ) 1) : g x + g (1-x) ≤ 1 := by
  by_contra! hs
  obtain ⟨m,t⟩ := exists_nat_gt ((1-g x)/(g x+g (1-x)-1))
  linarith only [(div_lt_iff₀ (sub_pos.mpr hs)).mp t,finite_rows h hx m]

lemma paired_integral :
    (∫ t in (-1:ℝ)..1, g t) = ∫ t in (0:ℝ)..1, g t + g (1-t) := by
  have c := h.regular
  have z : Continuous (fun t => g (1-t)) := c.comp (continuous_const.sub continuous_id')
  have e := integral_comp_neg (a := (0:ℝ)) (b := 1) g
  simp only [neg_zero,h.symmetric] at e
  rw [integral_add (c.intervalIntegrable _ _) (z.intervalIntegrable _ _),
    integral_comp_sub_left g,sub_self,sub_zero,
    ← integral_add_adjacent_intervals (c.intervalIntegrable _ (0:ℝ)) (c.intervalIntegrable _ _),
    ← e]

/-- An interval integral bound via two shifted rows of points. -/
theorem upper : (∫ t in (-1:ℝ)..1, g t) ≤ 1 := by
  rw [paired_integral h]
  have c : Continuous (fun t => g t + g (1-t)) :=
    h.regular.add (h.regular.comp (continuous_const.sub continuous_id'))
  have a := integral_mono_on zero_le_one
    (c.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (intervalIntegrable_const (c := (1:ℝ))) (fun _ hx => reflection h hx)
  simpa using a

end Turan
end Twist
