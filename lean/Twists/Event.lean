import Twists.Average

open Finset

namespace Twist

open scoped Classical in
noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0

noncomputable def prob (s : Finset ℕ) (P : ℕ → Prop) := avg s fun p => flag (P p)

@[simp]
lemma flag_yes {P : Prop} (h : P) : flag P = 1 := if_pos h
@[simp]
lemma flag_no {P : Prop} (h : ¬P) : flag P = 0 := if_neg h

variable {s : Finset ℕ} {P Q : ℕ → Prop}

theorem prob_eq (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    prob s P = ((s.filter P).card : ℝ)/s.card := by
  unfold prob avg
  rw [← Finset.sum_boole]
  congr 1
  exact sum_congr rfl fun p _ => by by_cases g : P p <;> simp [g]

lemma prob_mono (h : ∀ p ∈ s, P p → Q p) : prob s P ≤ prob s Q := by
  apply avg_mono
  intro p hp
  by_cases g : P p
  · simp [g,h p hp g]
  · by_cases j : Q p <;> simp [g,j]

lemma prob_congr (h : ∀ p ∈ s, P p ↔ Q p) : prob s P = prob s Q :=
  le_antisymm (prob_mono fun p hp => (h p hp).mp) (prob_mono fun p hp => (h p hp).mpr)

lemma prob_unit (hs : s.Nonempty) (P : ℕ → Prop) : prob s P ≤ 1 := by
  apply le_trans _ (avg_const hs 1).le
  exact avg_mono fun p _ => by by_cases j : P p <;> simp [j]

lemma prob_none (h : ∀ p ∈ s, ¬P p) : prob s P = 0 := by
  unfold prob avg
  rw [sum_eq_zero fun p hp => flag_no (h p hp),zero_div]

end Twist
