import Twists.Action
import Twists.BinarySpace

open Finset
open scoped symmDiff

namespace Twist

variable (K : Type) [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {P : Finset ℕ}

/-- Kummer bound deduced from the actual Galois action of a finite extension. -/
theorem kummer (hp : ∀ i ∈ P, Nat.Prime i) :
    RadicalAction (relations K P) (Module.finrank ℚ K) := by
  classical
  let G := K ≃ₐ[ℚ] K
  letI ft := Fintype.ofFinite G
  have he : Fintype.card G = Module.finrank ℚ K :=
    (Nat.card_eq_fintype_card.symm).trans (IsGalois.card_aut_eq_finrank ℚ K)
  refine ⟨G,inferInstance,ft, fun J (g : G) => (action J g : ℝ),he,?_⟩
  constructor
  · intro g
    have e : action ∅ g = 1 := if_pos ⟨1,by simp [number],by simp⟩
    rw [e,Int.cast_one]
  · intro J hj
    obtain ⟨_,x,hx⟩ := mem_relations.mp hj
    have e : action J (1 : G) = 1 := if_pos ⟨x,hx,AlgEquiv.one_apply _⟩
    rw [e,Int.cast_one]
  · intro J hj g f
    obtain ⟨a,x,hx⟩ := mem_relations.mp hj
    rw [action_comp g f hx (number_pos hp a),Int.cast_mul]
  · intro J hj A ha g
    obtain ⟨a,x,hx⟩ := mem_relations.mp hj
    obtain ⟨b,y,hy⟩ := mem_relations.mp ha
    rw [action_product g hx hy (number_pos hp a) (number_pos hp b)
      (number_pos hp (inter_subset_left.trans a)),Int.cast_mul]
  · intro J hj hn
    obtain ⟨a,x,hx⟩ := mem_relations.mp hj
    obtain ⟨g,e⟩ := action_moves (fun i h => hp i (a h)) hn hx
    exact ⟨g,by rw [e]; norm_num⟩

/-- A coordinate basis of tests, with its size measured by the actual
binary dimension. Every nonempty surviving product lacks a root in K. -/
theorem field_pivots (hp : ∀ i ∈ P, Nat.Prime i) :
    ∃ D ⊆ P, D.card = Module.finrank (ZMod 2) (binary_relations K hp).space ∧
      2^D.card ≤ Module.finrank ℚ K ∧
      ∀ J ⊆ P \ D, J ≠ ∅ → ¬HasRoot K (number J) := by
  have a := kummer K hp
  have b := binary_relations K hp
  obtain ⟨D,hd,e,hl,hj⟩ := a.pivots b
  refine ⟨D,hd,(Nat.pow_right_inj (by decide : 1 < 2)).mp
    (e.trans b.dimension.symm),hl,?_⟩
  intro J h hs hr
  exact hs (hj J (mem_relations.mpr ⟨h.trans sdiff_subset,hr⟩) h)

end Twist
