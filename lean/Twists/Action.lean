import Twists.Radicals
import Mathlib.Algebra.Algebra.Rat
import Twists.Characters
import Mathlib.Tactic.Ring

open Finset
open scoped symmDiff

namespace Twist

variable {K : Type} [Field K] [CharZero K]

noncomputable def action (J : Finset ℕ) (g : K ≃ₐ[ℚ] K) : ℤ := by
  classical
  exact if ∃ y : K, y^2 = (number J : K) ∧ g y = y then 1 else -1

variable {J A : Finset ℕ} {x y : K}

lemma action_rule (g : K ≃ₐ[ℚ] K) (hx : x^2 = (number J : K)) :
    g x = (action J g : K) * x := by
  classical
  unfold action
  split
  · rename_i h
    obtain ⟨z,hz,he⟩ := h
    rw [Int.cast_one,one_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hz.symm) with e|e
    · rw [e,he]
    · rw [e,map_neg,he]
  · rename_i h
    have g₂ : (g x)^2 = x^2 := by rw [← map_pow,hx,map_natCast]
    simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp g₂).resolve_left (fun e => h ⟨x,hx,e⟩)

lemma radical_nonzero (hx : x^2 = (number J : K)) (h : 0 < number J) : x ≠ 0 := by
  intro he
  have g : (number J : K) ≠ 0 := by exact_mod_cast h.ne'
  apply g
  rw [← hx,he,zero_pow (by decide : 2 ≠ 0)]

lemma action_comp (g f : K ≃ₐ[ℚ] K) (hx : x^2 = (number J : K)) (h : 0 < number J) :
    action J (g*f) = action J g * action J f := by
  apply (Int.cast_injective (α := K))
  apply mul_right_cancel₀ (radical_nonzero hx h)
  rw [← action_rule (g*f) hx,AlgEquiv.mul_apply,action_rule f hx,map_mul,
    map_intCast,action_rule g hx,Int.cast_mul]
  ring

lemma action_product (g : K ≃ₐ[ℚ] K) (hx : x^2 = (number J : K))
    (hy : y^2 = (number A : K)) (hj : 0 < number J) (ha : 0 < number A)
    (hm : 0 < number (J ∩ A)) :
    action (J ∆ A) g = action J g * action A g := by
  have z := root_quotient hm hx hy
  have hd : (number (J ∩ A) : K) ≠ 0 := by exact_mod_cast hm.ne'
  apply (Int.cast_injective (α := K))
  apply mul_right_cancel₀ (div_ne_zero
    (mul_ne_zero (radical_nonzero hx hj) (radical_nonzero hy ha)) hd)
  rw [← action_rule g z,map_div₀,map_mul,map_natCast,action_rule g hx,action_rule g hy,
    Int.cast_mul]
  ring

lemma action_moves [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hp : ∀ i ∈ J, Nat.Prime i) (hne : J ≠ ∅)
    (hx : x^2 = (number J : K)) :
    ∃ g : K ≃ₐ[ℚ] K, action J g = -1 := by
  classical
  by_contra h
  have fix (g : K ≃ₐ[ℚ] K) : g x = x := by
    have q : action J g ≠ -1 := fun e => h ⟨g,e⟩
    have r : action J g = 1 := by
      unfold action at q ⊢
      split
      · rfl
      · rename_i h'
        exact (q (if_neg h')).elim
    rw [action_rule g hx,r,Int.cast_one,one_mul]
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x).mpr fix
  apply separate hp hne
  refine ⟨a,?_⟩
  apply (algebraMap ℚ K).injective
  rw [map_natCast,map_mul,ha,← sq,hx]

end Twist
