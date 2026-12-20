import Twists.Decompose
import Twists.Discard

open Real Finset

namespace Twist

noncomputable def Params.localCost (P : Params) :=
  (2*P.K+2)+200*(1+P.level)+104*P.pivotCap

noncomputable def Params.rough (P : Params) := P.localCost + 48

lemma Params.local_pos (P : Params) : 0 < P.localCost := by
  unfold Params.localCost
  linarith only [P.level_one,P.pivot_one,P.hc]

lemma Params.rough_pos (P : Params) : 0 < P.rough := by
  unfold Params.rough
  linarith only [P.local_pos]

noncomputable def retained (w : Window) (u : ℝ) (D : Finset ℕ) :=
  good w.N u \ D

noncomputable def linearScore (w : Window) (E : Curve) (u : ℝ) (D : Finset ℕ) :=
  score (retained w u D) (coeff E u) signAt

variable {P : Params} {w : Window} {E : Curve} {u : ℝ} {D : Finset ℕ} {p : ℕ}

/-- Detection with the full signed square sum, before estimating it. -/
theorem rank_cost (h : Window.Admissible P w) (e : Local w E)
    (a : Explicit P w E) (hu : 1 ≤ u) (ut : u < w.T) (hd : D ⊆ good w.N u)
    {A B : ℝ} (ba : BadCost w.N A) (bo : ∑ i ∈ D, log i / √i ≤ B)
    (hp : p ∈ w.sample) :
    E.rank p * u ≤ P.d*w.T - 2*linearScore w E u D p +
      2*squares w E u + ((2*P.K+2)+8*A+4*B) := by
  have b := a p hp u hu ut
  rw [linear_split e h hp ut.le hd, square_split e h hp hu ut.le] at b
  have c := e.log_conductor h hp
  have l := (abs_le.mp (e.bad_linear ba hp hu)).1
  have s := (abs_le.mp (e.bad_square ba hp hu)).1
  have o := (abs_le.mp (e.omit h hp hu ut.le hd bo)).1
  unfold linearScore retained
  linarith only [b,c,l,s,o]

theorem rank_reduced (h : Window.Admissible P w) (e : Local w E)
    (a : Explicit P w E) (hu : 1 ≤ u) (ut : u < w.T) (hd : D ⊆ good w.N u)
    (hc : (D.card:ℝ) ≤ P.pivotCap*w.T) (hp : p ∈ w.sample) :
    E.rank p * u ≤ P.d*w.T - 2*linearScore w E u D p +
      2*squares w E u + P.localCost*loss w.T := by
  have v := rank_cost h e a hu ut hd (fun _ => bad_loss h)
    (delete_loss h (fun _ hi => in_good (hd hi)) hc) hp
  have g := le_mul_of_one_le_right (show 0 ≤ 2*P.K+2 by linarith only [P.hc])
    (one_le_loss h.time)
  unfold Params.localCost
  linarith only [v,g]

theorem rank_inequality (h : Window.Admissible P w) (e : Local w E)
    (a : Explicit P w E) (hu : 1 ≤ u) (ut : u < w.T) (hd : Selected P w u D)
    (hp : p ∈ w.sample) :
    E.rank p * u ≤ P.d*w.T - 2*linearScore w E u D p +
      2*squares w E u + P.localCost*loss w.T := by
  exact rank_reduced h e a hu ut hd.subset hd.card hp

/-- No symmetric-square hypothesis is used in the detector for high ranks. -/
theorem rough_rank (h : Window.Admissible P w) (e : Local w E)
    (a : Explicit P w E) (hu : 1 ≤ u) (ut : u < w.T) (hd : Selected P w u D)
    (hp : p ∈ w.sample) :
    E.rank p * u ≤ P.d*w.T + 2*|linearScore w E u D p| + u + P.rough*loss w.T := by
  have b := rank_inequality h e a hu ut hd hp
  have g := (abs_le.mp (e.square_abs hu)).2
  unfold Params.rough
  linarith only [b,g,one_le_loss h.time, neg_le_abs (linearScore w E u D p)]

lemma retained_good (w : Window) (u : ℝ) (D : Finset ℕ) :
    retained w u D ⊆ good w.N u := sdiff_subset

lemma trivial_score (h : Window.Admissible P w) (e : Local w E)
    (hu : 1 ≤ u) (ut : u ≤ w.T) (D : Finset ℕ) (hp : p ∈ w.sample) :
    |linearScore w E u D p| ≤ 48 * exp (u/2) := by
  have i := retained_good w u D
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (e.mass hu i))
  unfold mass
  apply sum_le_sum
  intro l hl
  rw [abs_mul]
  rcases h.signed ut i l hl p hp with g|g <;> simp [g]

end Twist
