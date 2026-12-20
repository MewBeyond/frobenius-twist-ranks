import Twists.Pivot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open Finset
open scoped symmDiff

namespace Twist

variable {G : Type} [Group G] [Fintype G]
  {W : Finset (Finset ℕ)} {χ : Finset ℕ → G → ℝ}

/-- The action of the Galois group on radicals, in support coordinates.
The final field expresses that a nonempty product of distinct primes is
not a rational square. -/
structure Signs (W : Finset (Finset ℕ)) (χ : Finset ℕ → G → ℝ) : Prop where
  neutral : ∀ g, χ ∅ g = 1
  unit : ∀ J ∈ W, χ J 1 = 1
  compose : ∀ J ∈ W, ∀ a b, χ J (a*b) = χ J a * χ J b
  product : ∀ J ∈ W, ∀ K ∈ W, ∀ a, χ (J ∆ K) a = χ J a * χ K a
  moves : ∀ J ∈ W, J ≠ ∅ → ∃ a, χ J a = -1

lemma Signs.orthogonal (h : Signs W χ) {J : Finset ℕ} (hj : J ∈ W) (hne : J ≠ ∅) :
    ∑ g, χ J g = 0 := by
  obtain ⟨a,ha⟩ := h.moves J hj hne
  have e : (∑ g, -χ J g) = ∑ g, χ J g := by
    apply Fintype.sum_equiv (Equiv.mulLeft a)
    intro g
    change -χ J g = χ J (a*g)
    rw [h.compose J hj, ha, neg_one_mul]
  rw [sum_neg_distrib] at e
  linarith

variable {P : Finset ℕ}

lemma Signs.row (h : Signs W χ) (hb : Binary P W) {J : Finset ℕ} (hj : J ∈ W) :
    ∑ K ∈ W, ∑ g, χ J g * χ K g = (Fintype.card G : ℝ) := by
  rw [sum_eq_single_of_mem J hj]
  · simp_rw [← h.product J hj J hj, symmDiff_self, Finset.bot_eq_empty, h.neutral]
    simp
  · intro K hK hn
    simp_rw [← h.product J hj K hK]
    apply h.orthogonal (hb.add J hj K hK)
    rw [ne_eq, ← Finset.bot_eq_empty, symmDiff_eq_bot]
    exact Ne.symm hn

theorem Signs.energy (h : Signs W χ) (hb : Binary P W) :
    (∑ g, (∑ J ∈ W, χ J g)^2) = (W.card : ℝ) * Fintype.card G := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ W, (Fintype.card G : ℝ) := by
      apply sum_congr rfl
      intro J hj
      rw [sum_comm]
      exact h.row hb hj
    _ = _ := by simp

theorem Signs.card (h : Signs W χ) (hb : Binary P W) :
    W.card ≤ Fintype.card G := by
  have e := single_le_sum (s := (univ : Finset G))
    (f := fun g => (∑ J ∈ W, χ J g)^2) (fun _ _ => sq_nonneg _) (mem_univ 1)
  dsimp only at e
  rw [h.energy hb, sum_congr rfl (fun J hj => h.unit J hj), sum_const, nsmul_eq_mul,
    mul_one, sq] at e
  have pos : (0 : ℝ) < W.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨∅,hb.zero⟩)
  exact_mod_cast (le_of_mul_le_mul_left e pos)

/-- Existence of the finite group and its action, without choosing labels
for group elements in the subsequent estimates. -/
def RadicalAction (W : Finset (Finset ℕ)) (n : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (χ : Finset ℕ → G → ℝ),
    Fintype.card G = n ∧ Signs W χ

theorem RadicalAction.pivots {n : ℕ} (h : RadicalAction W n) (hb : Binary P W) :
    ∃ D ⊆ P, 2 ^ D.card = W.card ∧ 2 ^ D.card ≤ n ∧
      ∀ J ∈ W, J ⊆ P \ D → J = ∅ := by
  obtain ⟨G, g, f, χ, rfl, ha⟩ := h
  obtain ⟨D, hd, e, r⟩ := hb.pivots
  exact ⟨D,hd,e,e.le.trans (ha.card hb),r⟩

end Twist
