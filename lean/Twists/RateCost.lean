import Twists.Mean
import Twists.SquareValue
import Twists.RateSupport

open Real Finset

namespace Twist
namespace Precise

noncomputable def coordinates (w : Window) := 1 + 2*log w.chosen.degree
noncomputable def noise (w : Window) :=
  (1+log w.T) + √(1+log w.N) + loss (coordinates w)
noncomputable def fixedCost (P : Params) := 2*P.K + 500 + 8*P.symCost

variable {P : Params} {w : Window} {E : Curve} {u : ℝ}

lemma coordinates_one (w : Window) : 1 ≤ coordinates w := by
  unfold coordinates
  linarith only [log_natCast_nonneg w.chosen.degree]

lemma noise_log (w : Window) : 1 + log w.T ≤ noise w := by
  unfold noise
  linarith only [one_le_loss (coordinates_one w),sqrt_nonneg (1+log w.N)]

lemma noise_one (h : Window.Admissible P w) : 1 ≤ noise w :=
  (le_add_of_nonneg_right (log_nonneg h.time)).trans (noise_log w)

theorem exact_losses (h : Core P w E) (y : Symmetric P w E) (t : 2 ≤ w.T)
    (a : 1 ≤ u) (b : u < w.T) {D : Finset ℕ} (d : Selected P w u D)
    (k : (D.card:ℝ) ≤ 2*log w.chosen.degree) (p : ℕ) (hp : p ∈ w.sample) :
    E.rank p*u ≤ P.d*w.T - 2*linearScore w E u D p + u/2 + fixedCost P*noise w := by
  have f : BadCost w.N (25*√(1+log w.N)) := fun _ r => divisorSum h.data.conductor r
  have i : (D.card:ℝ) ≤ coordinates w := k.trans (le_add_of_nonneg_left zero_le_one)
  have g := rank_cost h.data h.localData h.formula a b d.subset f
    (deletion (fun _ hi => in_good (d.subset hi)) (coordinates_one w) i) hp
  have s := (abs_le.mp (square_value h.data h.localData y t a b.le)).2
  have j := P.sym_nonneg
  have l := div_le_self (by positivity : 0 ≤ 4*P.symCost) (one_le_pow₀ h.data.time (n := 3))
  have c : 0 ≤ 2*P.K+56+8*P.symCost := by linarith only [P.hc,j]
  have x := le_mul_of_one_le_right c (noise_one h.data)
  unfold fixedCost
  unfold noise at x ⊢
  unfold loss at x ⊢
  linarith only [s,g,j,x,l,log_nonneg h.data.time,sqrt_nonneg (1+log w.N),
    sqrt_nonneg (coordinates w*(1+log (coordinates w)))]

theorem cost_mean (h : Core P w E) (y : Symmetric P w E)
    (t : 2 ≤ w.T) (hb : P.bias w.T ≤ 1) (a : 1 ≤ u) (b : u < w.T)
    (z : P.bias w.T * exp (u/2) ≤ 1) :
    w.sample.Nonempty ∧
    rankMean w E*u ≤ P.d*w.T + u/2 + fixedCost P*noise w + 96 := by
  obtain ⟨D,d,_,k⟩ := select_all h.data h.smooth h.lifts hb (zero_le_one.trans a)
  have s := (h.data.size h.smooth hb).pos
  exact ⟨s,average_detector h.localData s a b d z (exact_losses h y t a b d k)⟩

end Precise
end Twist
