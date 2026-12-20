import Twists.Bands
import Twists.Event

open Finset Real

namespace Twist
namespace Band

noncomputable def threshold (T L : ℝ) (j : ℕ) := T / (4 * L * (j+1 : ℝ)^2)

lemma threshold_pos {T L : ℝ} (ht : 0 < T) (hl : 0 < L) (j : ℕ) :
    0 < threshold T L j := by unfold threshold; positivity

lemma reciprocal_squares (m : ℕ) :
    ∑ j ∈ range m, 1/(j+1 : ℝ)^2 ≤ 2 - 2/(m+1 : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ]
    refine (add_le_add_right ih _).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma small_thresholds {T L : ℝ} (ht : 0 < T) (hl : 0 < L) :
    ∑ j ∈ indices L, threshold T L j < T/L := by
  have k : (∑ j ∈ indices L, 1/(j+1 : ℝ)^2) ≤ 2 :=
    (reciprocal_squares _).trans (sub_le_self _ (by positivity))
  have h (j : ℕ) : threshold T L j = (T/(4*L)) * (1/(j+1 : ℝ)^2) := by
    unfold threshold
    field_simp
  simp_rw [h,← mul_sum]
  exact (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ T/(4*L))).trans_lt (by
    field_simp
    linarith)

lemma split_sum {N : ℕ} {I : Finset ℕ} {u L : ℝ}
    (hi : I ⊆ good N u) (hu : 0 < u) (hl : 0 < L)
    (b : ℕ → ℝ) (p : ℕ) :
    score I b signAt p = ∑ j ∈ indices L, score (part I u L j) b signAt p := by
  unfold score part
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i h => ?_
  simp [active hu hl hi h]

lemma large_part {N : ℕ} {I : Finset ℕ} {u L T : ℝ}
    (hi : I ⊆ good N u) (hu : 0 < u) (hl : 0 < L) (ht : 0 < T)
    {b : ℕ → ℝ} {p : ℕ} (h : T/L ≤ |score I b signAt p|) :
    ∃ j ∈ indices L, threshold T L j ≤ |score (part I u L j) b signAt p| := by
  by_contra z
  push_neg at z
  rw [split_sum hi hu hl] at h
  exact (small_thresholds ht hl).not_ge
    ((h.trans (abs_sum_le_sum_abs _ _)).trans (sum_le_sum fun _ hj => (z _ hj).le))

theorem probability_cover {s : Finset ℕ} {I : Finset ℕ} {A : ℕ → Prop}
    {B : ℕ → ℕ → Prop} (h : ∀ p ∈ s, A p → ∃ j ∈ I, B j p) :
    prob s A ≤ ∑ j ∈ I, prob s (B j) := by
  have a (p j : ℕ) : 0 ≤ flag (B j p) := by by_cases g : B j p <;> simp [g]
  unfold prob
  rw [← avg_sum]
  refine avg_mono fun p hp => ?_
  by_cases g : A p
  · obtain ⟨j,hj,r⟩ := h p hp g
    have e := single_le_sum (s := I) (f := fun i => flag (B i p)) (fun i _ => a p i) hj
    rwa [flag_yes g,← flag_yes r]
  rw [flag_no g]
  exact sum_nonneg fun i _ => a p i

end Band
end Twist
