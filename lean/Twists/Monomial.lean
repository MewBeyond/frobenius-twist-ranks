import Twists.Average
import Twists.Pivot
import Mathlib.Data.Finset.Powerset

open Finset
open scoped symmDiff

namespace Twist

noncomputable def word {Ω : Type*} (x : ℕ → Ω → ℝ) (J : Finset ℕ) (p : Ω) :=
  ∏ i ∈ J, x i p

noncomputable def score {Ω : Type*} (I : Finset ℕ) (b : ℕ → ℝ) (x : ℕ → Ω → ℝ) (p : Ω) :=
  ∑ i ∈ I, b i * x i p

def Signed {Ω : Type*} (s : Finset Ω) (I : Finset ℕ) (x : ℕ → Ω → ℝ) : Prop :=
  ∀ i ∈ I, ∀ p ∈ s, x i p = 1 ∨ x i p = -1

/-- Uniform bounds only on nonempty square-free products. -/
def Mixed {Ω : Type*} (s : Finset Ω) (I : Finset ℕ) (x : ℕ → Ω → ℝ)
    (m : ℕ) (β : ℝ) : Prop :=
  ∀ J ⊆ I, J ≠ ∅ → J.card ≤ m → |avg s (word x J)| ≤ β

variable {Ω : Type*} {s : Finset Ω} {I J : Finset ℕ} {x : ℕ → Ω → ℝ}

lemma word_sign (h : Signed s I x) (hj : J ⊆ I) {p : Ω} (hp : p ∈ s) :
    word x J p = 1 ∨ word x J p = -1 := by
  induction J using Finset.induction_on with
  | empty => simp [word]
  | @insert i J hi ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hj
    specialize ih h₂
    unfold word at *
    rw [prod_insert hi]
    rcases h i h₁ p hp with a|a <;> rcases ih with b|b <;> simp [a,b]

lemma flip_in {i : ℕ} (h : i ∈ J) : J ∆ {i} = J.erase i := by
  ext j
  by_cases e : j = i
  · subst j; simp [mem_symmDiff,h]
  · simp [mem_symmDiff,e]

lemma flip_out {i : ℕ} (h : i ∉ J) : J ∆ {i} = insert i J := by
  ext j
  by_cases e : j = i
  · subst j; simp [mem_symmDiff,h]
  · simp [mem_symmDiff,e]

lemma flip_card (J : Finset ℕ) (i : ℕ) : (J ∆ {i}).card ≤ J.card + 1 := by
  by_cases h : i ∈ J
  · rw [flip_in h]
    exact le_trans (card_le_card (erase_subset i J)) (Nat.le_succ _)
  · rw [flip_out h,card_insert_of_notMem h]

lemma flip_subset {i : ℕ} (hi : i ∈ I) (hj : J ⊆ I) : J ∆ {i} ⊆ I := by
  by_cases h : i ∈ J
  · rw [flip_in h]
    exact (erase_subset _ _).trans hj
  · rw [flip_out h]
    exact insert_subset hi hj

theorem word_flip {i : ℕ} {p : Ω} (h : x i p = 1 ∨ x i p = -1) :
    word x (J ∆ {i}) p = x i p * word x J p := by
  unfold word
  by_cases e : i ∈ J
  · rw [flip_in e,← mul_prod_erase J (fun j => x j p) e,← mul_assoc]
    rcases h with a|a <;> simp [a]
  · rw [flip_out e,prod_insert e]

end Twist
