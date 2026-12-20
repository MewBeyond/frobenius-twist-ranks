import Twists.Centered
import Twists.Detector

open Finset Real

namespace Twist

variable {P : Params} {w : Window} {E : Curve} {u : ℝ}

lemma centered_head_log (e : Local w E) (ht : 2 ≤ w.T) (hu : 1 ≤ u) :
    |∑ i ∈ early w u, U E i * sqWeight u i| ≤ 30*(1+log w.T) := by
  have a := prime_over (s := early w u) (by linarith [split_sufficient ht] : 1 ≤ splitAt w.T)
    (fun _ hi => ⟨in_good (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  rw [splitAt, Real.log_pow] at a
  push_cast at a
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ early w u, 3*(log i / i) := by
      apply sum_le_sum
      intro i hi
      have g := (mem_filter.mp hi).1
      have hi' := (mem_filter.mp g).1
      have hb := (sq_control hu hi').1
      have p := in_good g
      have q := (taper_bounds (zero_lt_one.trans_le hu) p
        (show 2*log i ≤ u by linarith only [log_primes hi'])).2
      rw [abs_mul,abs_of_nonneg hb]
      refine mul_le_mul (e.sq_bound g).1 ?_ hb (by norm_num)
      simpa only [sqWeight,← mul_div_assoc,mul_one] using
        mul_le_mul_of_nonneg_left q (logPrime p)
    _ ≤ 30*(1+log w.T) := by
      rw [← mul_sum]
      linarith only [a]

lemma centered_head (e : Local w E) (ht : 2 ≤ w.T) (hu : 1 ≤ u) :
    |∑ i ∈ early w u, U E i * sqWeight u i| ≤ 30*loss w.T := by
  exact (centered_head_log e ht hu).trans (mul_le_mul_of_nonneg_left
    (log_le_loss (by linarith only [ht])) (by norm_num))

/-- The contribution after multiplication by 2 from the explicit formula. -/
theorem square_half (h : Window.Admissible P w) (e : Local w E)
    (y : Symmetric P w E) (ht : 2 ≤ w.T) (hu : 1 ≤ u) (ut : u ≤ w.T) :
    2*squares w E u ≤ u/2 + (84+8*P.symCost)*loss w.T := by
  have tri := triangle (s := good w.N (u/2)) hu fun i hi => in_good hi
  change (∑ i ∈ good w.N (u/2), sqWeight u i) ≤ _ at tri
  have d := centered_tail y h ht hu ut
  have m := P.sym_nonneg
  have l := one_le_loss h.time
  have a := d.trans (div_le_self (by positivity) (one_le_pow₀ h.time))
  have b := centered_head e ht hu
  have eq : squares w E u =
      (∑ i ∈ good w.N (u/2), sqWeight u i) -
        ((∑ i ∈ early w u, U E i * sqWeight u i) +
          ∑ i ∈ late w u, U E i * sqWeight u i) := by
    unfold early late
    rw [sum_filter_add_sum_filter_not,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  linarith only [tri,(abs_le.mp a).1,(abs_le.mp b).1,l,le_mul_of_one_le_right m l]

noncomputable def Params.fine (P : Params) := P.localCost + 84 + 8*P.symCost

lemma Params.fine_pos (P : Params) : 0 < P.fine := by
  unfold Params.fine
  linarith only [P.local_pos,P.sym_nonneg]

theorem fine_rank (h : Window.Admissible P w) (e : Local w E) (a : Explicit P w E)
    (y : Symmetric P w E) (ht : 2 ≤ w.T) (hu : 1 ≤ u) (ut : u < w.T)
    {D : Finset ℕ} (hd : Selected P w u D) {p : ℕ} (hp : p ∈ w.sample) :
    E.rank p * u ≤ P.d*w.T - 2*linearScore w E u D p + u/2 + P.fine*loss w.T := by
  unfold Params.fine
  linarith only [rank_inequality h e a hu ut hd hp,square_half h e y ht hu ut.le]

end Twist
