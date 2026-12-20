import Twists.Support
import Twists.Markov

open Real Finset

namespace Twist
namespace Choice

variable {P : Params} {b R : ℝ} (a : Choice P b) {w : Window} {E : Curve}

theorem force_score (h : Window.Admissible P w) (e : Local w E) (f : Explicit P w E)
    (hr : a.A < R) (hg : a.A/a.gap ≤ R) (ht : R ≤ w.T)
    (hs : P.rough*loss w.T ≤ a.gap*w.T)
    {D : Finset ℕ} (hd : Selected P w (a.length R w.T) D) {p : ℕ}
    (hp : p ∈ w.sample) (he : R ≤ E.rank p) :
    a.gap*w.T ≤ |linearScore w E (a.length R w.T) D p| := by
  have pp := a.A_pos.trans hr
  have u := a.length_lower pp ht
  have z := rough_rank h e f u (a.length_upper hr h.t_pos) hd hp
  have l := mul_le_mul_of_nonneg_left he (zero_le_one.trans u)
  rw [a.length_eq pp] at l
  have m := a.length_gap pp h.t_pos.le hg
  unfold gap at m hs ⊢
  linarith only [m,hs,l,z]

theorem markov_step (h : Window.Admissible P w) (e : Local w E) (f : Explicit P w E)
    (hr : a.A < R) (hg : a.A/a.gap ≤ R) (ht : R ≤ w.T)
    (hs : P.rough*loss w.T ≤ a.gap*w.T)
    {D : Finset ℕ} (hd : Selected P w (a.length R w.T) D) :
    prob w.sample (fun p => R ≤ E.rank p) * (a.gap*w.T)^(2*a.moment R) ≤
      avg w.sample (fun p => linearScore w E (a.length R w.T) D p ^ (2*a.moment R)) :=
  even_markov (mul_pos a.gap_pos h.t_pos).le (fun _ => a.force_score h e f hr hg ht hs hd) _

end Choice
end Twist
