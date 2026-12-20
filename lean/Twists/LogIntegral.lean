import Twists.Steps

open Finset Real MeasureTheory

namespace Twist

theorem PrefixCounts.integral {s : Finset ℕ} {T H δ E : ℝ}
    (b : PrefixCounts s T H δ E) (hs : InWindow s (exp T) H) (ht : 0 < T) (hh : 0 ≤ H) :
    |s.card - δ * (∫ v in exp T..exp T+H, (log v)⁻¹)| ≤ δ*E/T := by
  have hx := one_lt_exp_iff.mpr ht
  have hy := le_add_of_nonneg_right (a := exp T) hh
  have eq := integration_count (s := s) hx hy (fun _ hp => (hs _ hp).2)
  have i : IntervalIntegrable (fun v => logCount s v * densityWeight v)
      volume (exp T) (exp T+H) := by
    rw [log_steps]
    exact IntervalIntegrable.sum _ (fun j _ => integrable_increment hx hy j)
  have g (v : ℝ) (hv : v ∈ Set.Icc (exp T) (exp T+H)) :
      affine (exp T) δ (-(δ*E)) v ≤ logCount s v ∧
      logCount s v ≤ affine (exp T) δ (δ*E) v := by
    have m := b (v-exp T) (sub_nonneg.mpr hv.1) (by linarith only [hv.2])
    rw [add_sub_cancel,abs_le] at m
    unfold affine
    constructor <;> linarith only [m]
  have l := remove_mono hx hy (affine_integrable hx hy δ (-(δ*E))) i
    (fun v hv => (g v hv).1)
  have u := remove_mono hx hy i (affine_integrable hx hy δ (δ*E))
    (fun v hv => (g v hv).2)
  rw [affine_value hx hy,eq,log_exp] at l u
  rw [div_eq_mul_inv,abs_le]
  constructor <;> linarith only [l,u]

theorem equal_weights {P : Params} {w : Window} (h : Window.Admissible P w)
    (r : Window.Chebotarev P w) :
    |w.sample.card - w.chosen.density * (∫ v in exp w.T..exp w.T+w.H, (log v)⁻¹)| ≤
      w.chosen.density * P.width w.T / w.T :=
  (h.count r).integral h.good_window h.t_pos h.h_pos.le

end Twist
