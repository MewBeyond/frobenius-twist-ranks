import Twists.Classes
import Twists.Cell

open Real Finset

namespace Twist

/-- The class of c in G with a choice of Frobenius representatives f.
The values of f at ramified primes are immaterial. -/
structure Represents {G : Type*} [Group G] (F : Cell) (c : G) (f : ℕ → G)
    (T H : ℝ) : Prop where
  degree : F.degree = Nat.card G
  size : F.size = (clSet c).ncard
  disc : 0 < F.disc
  primes : ∀ p : ℕ, p ∈ F.primes ↔
    p.Prime ∧ exp T < p ∧ p ≤ exp T + H ∧ ¬p ∣ F.disc ∧ IsConj c (f p)

structure RelativeDisc (F M : Cell) (a : ℕ) : Prop where
  below : F.disc ∣ M.disc
  above : M.disc ∣ F.disc^2 * (4*a)^F.degree

variable {G : Type*} [Group G] {F M : Cell} {a p : ℕ}
    {c : G} {f : ℕ → G} {T H : ℝ}

/-- The new ramified primes can only divide 2a. -/
theorem RelativeDisc.unramified (r : RelativeDisc F M a) (hp : p.Prime)
    (h₂ : ¬p ∣ 2) (ha : ¬p ∣ a) : p ∣ M.disc ↔ p ∣ F.disc := by
  refine ⟨fun h => ?_,fun h => h.trans r.below⟩
  rcases hp.dvd_mul.mp (h.trans r.above) with x|x
  · exact hp.dvd_of_dvd_pow x
  · rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow x) with y|y
    · exact (h₂ (hp.dvd_of_dvd_pow (m := 2) (n := 2) y)).elim
    · exact (ha y).elim

lemma Represents.regular [Finite G] (r : Represents F c f T H) : Regular F T H := by
  refine ⟨r.degree.symm ▸ Nat.card_pos,r.disc,?_,?_,?_⟩
  · rw [r.size,Set.ncard_pos (Set.toFinite _)]
    exact ⟨c,IsConj.refl c⟩
  · rw [r.degree,r.size]
    exact Set.ncard_le_card _
  intro p hp
  obtain ⟨i,u,v,_⟩ := (r.primes _).mp hp
  exact ⟨i,u,v⟩

theorem Represents.sample (r : Represents F c f T H) (N p : ℕ) :
    p ∈ F.sample N ↔ p.Prime ∧ exp T < p ∧ p ≤ exp T+H ∧
      ¬p ∣ 2*N*F.disc ∧ IsConj c (f p) := by
  rw [Cell.sample,clean,mem_filter,r.primes]
  by_cases h : p.Prime
  · rw [h.dvd_mul (m := 2*N) (n := F.disc),not_or]
    tauto
  · simp [h]

end Twist
