import Twists.Abel

open Finset Real

namespace Twist

/-- All statistics on finite samples use counting probability. -/
noncomputable def avg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ p ∈ s, f p) / s.card

variable {α ι : Type*} {s : Finset α}

lemma avg_congr {f g : α → ℝ} (he : ∀ p ∈ s, f p = g p) :
    avg s f = avg s g := by
  unfold avg
  rw [sum_congr rfl he]

lemma avg_mono {f g : α → ℝ} (he : ∀ p ∈ s, f p ≤ g p) :
    avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum he) (Nat.cast_nonneg _)

lemma avg_const (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

lemma avg_add (s : Finset α) (f g : α → ℝ) :
    avg s (fun p => f p + g p) = avg s f + avg s g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma avg_sub (s : Finset α) (f g : α → ℝ) :
    avg s (fun p => f p - g p) = avg s f - avg s g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

lemma avg_scale (s : Finset α) (f : α → ℝ) (c : ℝ) :
    avg s (fun p => c * f p) = c * avg s f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

lemma avg_mul (s : Finset α) (f : α → ℝ) (c : ℝ) :
    avg s (fun p => f p * c) = avg s f * c := by
  rw [avg,avg,← sum_mul,div_mul_eq_mul_div]

lemma avg_sum (s : Finset α) (t : Finset ι) (f : α → ι → ℝ) :
    avg s (fun p => ∑ i ∈ t, f p i) = ∑ i ∈ t, avg s (fun p => f p i) := by
  unfold avg
  simp_rw [div_eq_mul_inv]
  rw [sum_comm,sum_mul]

lemma abs_avg {f : α → ℝ} : |avg s f| ≤ avg s (fun p => |f p|) := by
  unfold avg
  rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ s.card by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma avg_nonneg {f : α → ℝ} (hf : ∀ p ∈ s, 0 ≤ f p) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg hf) (Nat.cast_nonneg _)

end Twist
