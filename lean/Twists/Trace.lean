import Twists.Curve

open Finset Real

namespace Twist

variable {P : Params} {w : Window} {E : Curve} {u : ℝ} {i p : ℕ}

lemma Window.Admissible.prime_info (h : Window.Admissible P w)
    (hp : p ∈ w.sample) : p.Prime ∧ p ≠ 2 ∧ exp w.T < p := by
  obtain ⟨a,b,_⟩ := h.good_window p hp
  exact ⟨a,Ne.symm (by exact_mod_cast ((base_two h.time).trans_lt b).ne),b⟩

lemma Window.Admissible.before (h : Window.Admissible P w) (hu : u ≤ w.T)
    (hp : p ∈ w.sample) (hi : i ∈ primes u) : i < p := by
  have b := (mem_primes.mp hi).2.2
  exact_mod_cast (b.trans (exp_le_exp.mpr hu)).trans_lt (h.prime_info hp).2.2

lemma Local.bound (e : Local w E) (hi : i ∈ good w.N u) : |E.trace i| ≤ 2 := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact e.hasse i (in_primes a) (mem_primes.mp a).2.1 b

lemma Local.sq_bound (e : Local w E) (hi : i ∈ good w.N u) :
    |U E i| ≤ 3 ∧ |1-U E i| ≤ 2 := by
  have h := abs_le.mp (e.bound hi)
  have h' : E.trace i ^ 2 ≤ 4 := by nlinarith
  unfold U
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h',sq_nonneg (E.trace i)]

lemma Local.linear (e : Local w E) (h : Window.Admissible P w)
    (hu : u ≤ w.T) (hp : p ∈ w.sample) (hi : i ∈ good w.N u) :
    E.first i p = signAt i p * E.trace i := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨g,f,_⟩ := mem_primes.mp a
  obtain ⟨m,q,_⟩ := h.prime_info hp
  rw [e.twist p hp i g f b (h.before hu hp a).ne, reciprocity m q g (by omega)]
  rfl

lemma Local.quadratic (e : Local w E) (h : Window.Admissible P w)
    (hu : u ≤ w.T) (hp : p ∈ w.sample) (hi : i ∈ good w.N u) :
    E.second i p = U E i - 1 := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨g,f,_⟩ := mem_primes.mp a
  have d := h.before hu hp a
  rw [e.square p hp i g f b d.ne,e.linear h hu hp hi,U]
  rcases legendre_sign (h.prime_info hp).1 g.pos d with k|k <;> rw [k] <;> ring

theorem odd_at (h : Window.Admissible P w) (r : RootLaw w E)
    (f : Force w E (-1)) (hp : p ∈ w.sample) : (-1 : ℤ) ^ E.rank p = -1 := by
  obtain ⟨a,b,_⟩ := h.prime_info hp
  rw [r.equation _ hp,r.formula _ hp,root_symbol a b,f _ hp]

end Twist
