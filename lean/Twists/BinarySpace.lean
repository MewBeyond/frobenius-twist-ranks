import Twists.Characters
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic

open Finset
open scoped symmDiff

namespace Twist

def bits (P J : Finset ℕ) (i : P) : ZMod 2 := if i.val ∈ J then 1 else 0

lemma bits_add (P J K : Finset ℕ) :
    bits P (J ∆ K) = bits P J + bits P K := by
  funext i
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hj : i.val ∈ J <;> by_cases hk : i.val ∈ K <;>
    simp [bits,mem_symmDiff,hj,hk,h]

variable {P : Finset ℕ} {W : Finset (Finset ℕ)}

lemma bits_unique {J K : Finset ℕ} (hj : J ⊆ P) (hk : K ⊆ P)
    (e : bits P J = bits P K) : J = K := by
  ext i
  by_cases hp : i ∈ P
  · have h := congrFun e ⟨i,hp⟩
    by_cases h₁ : i ∈ J <;> by_cases h₂ : i ∈ K <;>
      simp_all [bits]
  · exact iff_of_false (fun h => hp (hj h)) (fun h => hp (hk h))

def Binary.space (hb : Binary P W) : Submodule (ZMod 2) (P → ZMod 2) where
  carrier := {v | ∃ J ∈ W, bits P J = v}
  zero_mem' := ⟨∅, hb.zero, by funext i; simp [bits]⟩
  add_mem' := by
    rintro _ _ ⟨J,hj,rfl⟩ ⟨K,hk,rfl⟩
    exact ⟨_,hb.add J hj K hk,bits_add P J K⟩
  smul_mem' := by
    rintro c _ ⟨J,hj,rfl⟩
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h c with rfl | rfl
    · exact ⟨∅,hb.zero,by funext i; simp [bits]⟩
    · exact ⟨J,hj,by simp⟩

theorem Binary.dimension (hb : Binary P W) :
    2 ^ Module.finrank (ZMod 2) hb.space = W.card := by
  classical
  let v : W → hb.space := fun J => ⟨bits P J.val, J.val,J.property,rfl⟩
  have e : Function.Bijective v := by
    constructor
    · intro J K h
      exact Subtype.ext (bits_unique (hb.support _ J.property) (hb.support _ K.property)
        (congrArg Subtype.val h))
    · rintro ⟨x,J,hJ,rfl⟩
      exact ⟨⟨J,hJ⟩, rfl⟩
  letI := Fintype.ofEquiv W (Equiv.ofBijective v e)
  have h := Fintype.card_congr (Equiv.ofBijective v e)
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at h
  exact h.symm

theorem RadicalAction.dimension {n : ℕ} (h : RadicalAction W n) (hb : Binary P W) :
    Module.finrank (ZMod 2) hb.space ≤ Nat.log 2 n ∧
    ∃ D ⊆ P, D.card = Module.finrank (ZMod 2) hb.space ∧
      ∀ J ∈ W, J ⊆ P \ D → J = ∅ := by
  obtain ⟨D,hd,e,hle,hh⟩ := h.pivots hb
  have hc := (Nat.pow_right_inj (by decide : 1 < 2)).mp (e.trans hb.dimension.symm)
  have hm := Nat.log_mono_right (b := 2) hle
  rw [Nat.log_pow (by decide), hc] at hm
  exact ⟨hm,D,hd,hc,hh⟩

end Twist
