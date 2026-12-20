import Twists.Reciprocity

open Finset

namespace Twist

variable {G : Type*} [Group G]

def clSet (c : G) : Set G := {g | IsConj c g}

lemma character_class {c g : G} {U : Type*} [CommGroup U]
    (χ : G →* U) (h : IsConj c g) : χ c = χ g := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp h
  rw [map_mul,map_mul,map_inv]
  exact isConj_iff_eq.mp (isConj_iff.mpr ⟨χ u,rfl⟩)

theorem product_class {g c : G} {v e : ℤˣ} :
    IsConj (c,e) (g,v) ↔ IsConj c g ∧ e = v := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hu⟩ := isConj_iff.mp h
    have h₁ : a*c*a⁻¹ = g := congrArg Prod.fst hu
    have h₂ : b*e*b⁻¹ = v := congrArg Prod.snd hu
    exact ⟨isConj_iff.mpr ⟨a,h₁⟩,isConj_iff_eq.mp (isConj_iff.mpr ⟨b,h₂⟩)⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨u,rfl⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨(u,1),by simp⟩

theorem product_card (c : G) (e : ℤˣ) :
    (clSet (c,e)).ncard = (clSet c).ncard := by
  have k : clSet (c,e) = clSet c ×ˢ ({e} : Set ℤˣ) := by
    ext ⟨g,v⟩
    exact product_class.trans (and_congr_right fun _ => eq_comm)
  rw [k,Set.ncard_prod,Set.ncard_singleton,mul_one]

lemma unit_degree : Nat.card ℤˣ = 2 := by
  have e : (Set.univ : Set ℤˣ) = {1,-1} := by
    ext x
    simp [Int.units_eq_one_or x]
  rw [← Set.ncard_univ,e,Set.ncard_pair (by decide : (1 : ℤˣ) ≠ -1)]

theorem product_degree (G : Type*) : Nat.card (G × ℤˣ) = 2 * Nat.card G := by
  rw [Nat.card_prod,unit_degree,mul_comm]

end Twist
