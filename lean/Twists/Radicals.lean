import Twists.Pivot
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.FieldTheory.Galois.Basic

open Finset
open scoped symmDiff

namespace Twist

def number (J : Finset ℕ) := ∏ i ∈ J, i

lemma separate {J : Finset ℕ} (hp : ∀ i ∈ J, Nat.Prime i) (hne : J ≠ ∅) :
    ¬ IsSquare (number J : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨a,ha⟩
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  have h := hp i hi
  have b : i ∣ a * a := ha ▸ (dvd_prod_of_mem (fun j => j) hi)
  have e : i ∣ a := (h.dvd_mul.mp b).elim id id
  have d : i*i ∣ i * ∏ j ∈ J.erase i, j := by
    rw [mul_prod_erase J (fun j => j) hi]
    change i * i ∣ number J
    rw [ha]
    exact mul_dvd_mul e e
  obtain ⟨j,hj,g⟩ := (h.prime.dvd_finset_prod_iff (fun j => j)).mp
    (Nat.dvd_of_mul_dvd_mul_left h.pos d)
  exact (mem_erase.mp hj).1 ((Nat.prime_dvd_prime_iff_eq h (hp j (mem_erase.mp hj).2)).mp g).symm

lemma number_add (J A : Finset ℕ) :
    number J * number A = number (J ∆ A) * number (J ∩ A)^2 := by
  have h : J ∩ A ⊆ J ∪ A := inter_subset_left.trans subset_union_left
  unfold number
  rw [symmDiff_eq_sup_sdiff_inf, sup_eq_union, inf_eq_inter, sq, ← mul_assoc,
    prod_sdiff h, prod_union_inter]

variable (K : Type) [Field K]

def HasRoot (K : Type) [Field K] (m : ℕ) := ∃ x : K, x^2 = (m : K)

noncomputable def relations (P : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact P.powerset.filter fun J => HasRoot K (number J)

variable {K} {P J A : Finset ℕ}

lemma mem_relations : J ∈ relations K P ↔ J ⊆ P ∧ HasRoot K (number J) := by
  classical
  simp [relations]

lemma number_pos (hp : ∀ i ∈ P, Nat.Prime i) (hj : J ⊆ P) : 0 < number J :=
  prod_pos fun i h => (hp i (hj h)).pos

lemma root_quotient [CharZero K] {x y : K} (h : 0 < number (J ∩ A))
    (hx : x^2 = (number J : K)) (hy : y^2 = (number A : K)) :
    (x*y / number (J ∩ A))^2 = (number (J ∆ A) : K) := by
  have d : (number (J ∩ A) : K) ≠ 0 := by exact_mod_cast h.ne'
  rw [div_pow,mul_pow,hx,hy,div_eq_iff (pow_ne_zero 2 d)]
  exact_mod_cast number_add J A

theorem binary_relations (K : Type) [Field K] [CharZero K]
    (hp : ∀ i ∈ P, Nat.Prime i) : Binary P (relations K P) where
  zero := mem_relations.mpr ⟨empty_subset _,1,by simp [number]⟩
  support := fun _ hj => (mem_relations.mp hj).1
  add := by
    intro J hj A ha
    obtain ⟨h₁,x,hx⟩ := mem_relations.mp hj
    obtain ⟨h₂,y,hy⟩ := mem_relations.mp ha
    refine mem_relations.mpr ⟨?_,_,root_quotient
      (number_pos hp (inter_subset_left.trans h₁)) hx hy⟩
    intro i hi
    rcases mem_symmDiff.mp hi with h|h
    · exact h₁ h.1
    · exact h₂ h.1

end Twist
