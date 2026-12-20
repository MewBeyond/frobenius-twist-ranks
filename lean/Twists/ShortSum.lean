import Twists.Bands

open Finset Real

namespace Twist
namespace Band

lemma short_sum {s : Finset ℕ} {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ v-a < log p ∧ log p ≤ v) :
    ∑ p ∈ s, log p / p ≤ a+25 := by
  have g (p) (hp : p ∈ s) : Nat.Prime p ∧ (p : ℝ) ≤ exp v :=
    ⟨(hs p hp).1,(log_le_iff_le_exp (by exact_mod_cast (hs p hp).1.pos : (0 : ℝ) < p)).mp
      (hs p hp).2.2⟩
  by_cases t : v-a ≤ 0
  · have h := prime_over (one_le_exp_iff.mpr hv) g
    rw [log_exp] at h
    linarith only [h,t]
  have k := one_le_exp_iff.mpr (le_of_not_ge t)
  let J := smallPrimes (exp (v-a))
  have d : Disjoint s J := by
    rw [disjoint_left]
    intro p hp j
    have h := ((mem_smallPrimes (exp_pos _).le).mp j).2
    exact (hs _ hp).2.1.not_ge
      ((log_le_iff_le_exp (by exact_mod_cast (hs p hp).1.pos : (0 : ℝ) < p)).mpr h)
  have e := prime_over (s := s ∪ J) (one_le_exp_iff.mpr hv) (by
    intro p hp
    rcases mem_union.mp hp with m|m
    · exact g p m
    obtain ⟨x,y⟩ := (mem_smallPrimes (exp_pos _).le).mp m
    exact ⟨x,y.trans (exp_le_exp.mpr (sub_le_self _ ha.le))⟩)
  have z := mertens k
  rw [log_exp] at z
  rw [sum_union d,log_exp] at e
  unfold J at e
  linarith only [z,e]

theorem band_sum {N j : ℕ} {I : Finset ℕ} {u L : ℝ} (hl : 0 < L) (hu : L ≤ u)
    (hi : I ⊆ good N u) (hj : j ∈ indices L) :
    ∑ p ∈ part I u L j, log p / p ≤ 26 * (u/L) := by
  have pu := hl.trans_le hu
  apply (short_sum (s := part I u L j) (top_nonneg pu hl hj) (div_pos pu hl) ?_).trans
  · linarith only [(one_le_div hl).mpr hu]
  intro p hp
  have k := location pu hl hi hp
  exact ⟨in_good (hi (mem_filter.mp hp).1),k.1,k.2.1⟩

end Band
end Twist
