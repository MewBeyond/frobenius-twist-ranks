import Twists.Absorb
import Twists.Mean
import Twists.Detect

open Real Finset

namespace Twist

noncomputable def tail (s : Finset ℕ) (r : ℕ → ℕ) (R : ℝ) := prob s fun p => R ≤ r p

namespace Choice

variable {P : Params} {b R : ℝ} (a : Choice P b) {w : Window} {E : Curve}

/-- The two contributions are divided by exactly the same power of T. -/
theorem large_rank (h : Core P w E) (hr : a.A < R) (hg : a.A/a.gap ≤ R)
    (ht : R ≤ w.T) (hb : P.bias w.T ≤ 1)
    (hs : P.rough*loss w.T ≤ a.gap*w.T)
    (hf : P.bias w.T * exp (a.slope*a.A*w.T) ≤ 1) :
    tail w.sample E.rank R ≤ 2 * (a.majorant / R)^(a.moment R) := by
  have d := h.data
  have q := h.localData
  have pp := a.A_pos.trans hr
  have u := a.length_lower pp ht
  have ut := a.length_upper hr d.t_pos
  have sz := (d.size h.smooth hb).pos
  obtain ⟨D,m⟩ := select_primes d h.smooth h.lifts hb (zero_le_one.trans u)
  apply le_of_mul_le_mul_right _ (pow_pos (mul_pos a.gap_pos d.t_pos) (2*a.moment R))
  exact (a.markov_step d q h.formula hr hg ht hs m).trans
    ((detector_moment d q sz u ut.le m (a.product_limit pp ht).le).trans
      (a.absorb_both pp ht d.time hf))

end Choice

end Twist
