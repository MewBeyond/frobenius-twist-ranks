import Twists.Prefix

open Finset Real

namespace Twist

/-- A size certificate for the equal-weight sample. -/
structure Size (s : Finset ℕ) (T H δ : ℝ) : Prop where
  pos : s.Nonempty
  lower : δ*H ≤ s.card * (4*T)
  upper : s.card * T ≤ 2*δ*H

variable {s : Finset ℕ} {T H δ E : ℝ}

lemma InWindow.total (hs : InWindow s (exp T) H) (hT : 1 ≤ T) (hh : H ≤ exp T) :
    s.card * T ≤ logCount s (exp T+H) ∧ logCount s (exp T+H) ≤ s.card * (2*T) := by
  rw [logCount,filter_eq_self.mpr (fun p h => (hs p h).2.2)]
  constructor
  · simpa using (sum_le_sum (s := s) fun i hi => (hs.logs hT hh hi).1)
  · simpa using (sum_le_sum (s := s) fun i hi => (hs.logs hT hh hi).2)

theorem PrefixCounts.size (b : PrefixCounts s T H δ E)
    (hs : InWindow s (exp T) H) (hT : 1 ≤ T) (hh : H ≤ exp T)
    (hd : 0 < δ) (hp : 0 < H) (he : 2*E ≤ H) : Size s T H δ := by
  have h := abs_le.mp (b H hp.le le_rfl)
  have h' := hs.total hT hh
  have hm := mul_le_mul_of_nonneg_left he hd.le
  have lo : δ*H ≤ s.card * (4*T) := by linarith only [h,h',hm]
  have q := mul_pos hd hp
  refine ⟨?_,lo,?_⟩
  · by_contra hf
    rw [not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero,zero_mul] at lo
    exact q.not_ge lo
  · linarith only [h,h',hm,q]

lemma Size.ratio (b : Size s T H δ) (hT : 1 ≤ T) :
    δ*H / (4*T) ≤ s.card ∧ (s.card : ℝ) ≤ 2*δ*H / T :=
  ⟨(div_le_iff₀ (by linarith)).mpr b.lower, (le_div_iff₀ (by linarith)).mpr b.upper⟩

end Twist
