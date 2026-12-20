import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Twists.Monomial

open Finset

namespace Twist

def star (p : ℕ) : ℤ := (-1 : ℤ)^((p-1)/2) * p

def symbol (a : ℤ) (p : ℕ) : ℤ :=
  if h : Nat.Prime p then @legendreSym p ⟨h⟩ a else 0

noncomputable def signAt (a p : ℕ) : ℝ := symbol a p

lemma at_prime {p : ℕ} [hp : Fact p.Prime] (a : ℤ) :
    symbol a p = legendreSym p a := dif_pos hp.out

lemma legendre_sign {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (h : i < p) :
    signAt i p = 1 ∨ signAt i p = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz : ((i : ℤ) : ZMod p) ≠ 0 := by
    rw [ne_eq,Int.cast_natCast,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hi h
  unfold signAt
  rw [at_prime]
  exact_mod_cast legendreSym.eq_one_or_neg_one p hz

lemma star_formula {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    star p = (-1 : ℤ)^(p/2) * p := by
  have h := hp.eq_two_or_odd.resolve_left ho
  rw [star,show (p-1)/2 = p/2 by omega]

lemma star_mod_four {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    star p % 4 = 1 := by
  rw [star_formula hp ho]
  have h := hp.eq_two_or_odd.resolve_left ho
  have e : (-1 : ℤ)^((p/2/2)*2) = 1 := by
    rw [mul_comm,pow_mul]; norm_num
  by_cases a : p/2 % 2 = 0
  · have g : p/2 = p/2/2*2 := by omega
    rw [g,e,one_mul]
    omega
  · have g : p/2 = p/2/2*2+1 := by omega
    rw [g,pow_succ,e]
    omega

theorem reciprocity {p i : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (hi : Nat.Prime i) (hi' : i ≠ 2) : symbol (star p) i = symbol i p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact i.Prime := ⟨hi⟩
  have e : legendreSym i ((-1 : ℤ)^(p/2)) = legendreSym i (-1) ^ (p/2) :=
    map_pow (legendreSym.hom i) (-1 : ℤ) (p/2)
  rw [at_prime,at_prime,star_formula hp ho,legendreSym.mul,e,legendreSym.at_neg_one hi',
    ZMod.χ₄_eq_neg_one_pow (hi.eq_two_or_odd.resolve_left hi'),← pow_mul,
    legendreSym.quadratic_reciprocity' hi' ho]

lemma root_symbol {p : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (N : ℕ) :
    (-1 : ℤ)^((p-1)/2) * symbol N p = symbol (-(N : ℤ)) p := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := hp.eq_two_or_odd.resolve_left ho
  rw [at_prime,at_prime,← neg_one_mul (N : ℤ),legendreSym.mul,legendreSym.at_neg_one ho,
    ZMod.χ₄_eq_neg_one_pow h,show (p-1)/2 = p/2 by omega]

lemma sign_product {p : ℕ} (hp : p.Prime) (J : Finset ℕ) :
    word signAt J p = signAt (∏ i ∈ J, i) p := by
  letI : Fact p.Prime := ⟨hp⟩
  have h : legendreSym p (∏ i ∈ J, (i : ℤ)) = ∏ i ∈ J, legendreSym p i :=
    map_prod (legendreSym.hom p) _ _
  unfold word signAt
  simp_rw [at_prime]
  rw [Nat.cast_prod,h,Int.cast_prod]

end Twist
