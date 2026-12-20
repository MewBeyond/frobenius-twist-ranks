import Twists.Frobenius
import Twists.Select

open Finset Real

namespace Twist

variable {G : Type*} [Group G] {F M : Cell} {a N : ℕ}
    {c : G} {f : ℕ → G} {e : ℤˣ} {g : ℕ → ℤˣ} {T H : ℝ}

lemma Represents.above (r : Represents F c f T H)
    (s : Represents M (c,e) (fun p => (f p,g p)) T H)
    (d : RelativeDisc F M a) (h : 0 < a) :
    M.degree = 2 * F.degree ∧ M.size = F.size ∧ Step F M a := by
  have k : M.degree = 2 * F.degree := by rw [r.degree,s.degree,product_degree]
  exact ⟨k,by rw [r.size,s.size,product_card],
    k.le,Nat.le_of_dvd (by have := r.disc; positivity) d.above⟩

theorem Represents.tagged (r : Represents F c f T H)
    (s : Represents M (c,e) (fun p => (f p,g p)) T H)
    (d : RelativeDisc F M a)
    (ha : ∀ p : ℕ, p.Prime → exp T < p → ¬p ∣ 2*N → ¬p ∣ a) (p : ℕ) :
    p ∈ M.sample N ↔ p ∈ F.sample N ∧ g p = e := by
  simp only [Cell.sample,clean,mem_filter,r.primes,s.primes,product_class]
  by_cases hp : p.Prime
  · by_cases ht : exp T < p
    · by_cases h : p ∣ 2*N
      · simp [h]
      · have k := d.unramified hp (fun b => h (dvd_mul_of_dvd_left b N)) (ha p hp ht h)
        rw [k,eq_comm (a := e)]
        tauto
    · simp [ht]
  · simp [hp]

theorem Represents.toLift (r : Represents F c f T H)
    (s : Represents M (c,e) (fun p => (f p,g p)) T H)
    (d : RelativeDisc F M a) (ha : 0 < a) (hx : (a : ℝ) ≤ exp T)
    (hχ : ∀ p ∈ F.sample N, (g p : ℤ) = symbol a p) :
    Lift F M N a (signAt a) ((e : ℤ) : ℝ) := by
  obtain ⟨k,l,m⟩ := r.above s d ha
  refine ⟨k,l,m.disc,?_⟩
  ext p
  have g₀ : ∀ i : ℕ, i.Prime → exp T < i → ¬i ∣ 2*N → ¬i ∣ a :=
    fun i _ hi _ => Nat.not_dvd_of_pos_of_lt ha (by exact_mod_cast hx.trans_lt hi)
  rw [r.tagged s d g₀, fibre,mem_filter]
  apply and_congr_right
  intro hp
  rw [signAt,← hχ p hp,Int.cast_inj]
  exact ⟨fun u => congrArg Units.val u,Units.ext⟩

end Twist
