import Twists.Walk

open Finset
open scoped symmDiff

namespace Twist

noncomputable def mass (I : Finset ℕ) (b : ℕ → ℝ) := ∑ i ∈ I, |b i|
noncomputable def variance (I : Finset ℕ) (b : ℕ → ℝ) := ∑ i ∈ I, (b i)^2
noncomputable def pairings (k : ℕ) := ∏ j ∈ range k, (2*(j : ℝ)+1)

lemma pairing_step (I : Finset ℕ) (b : ℕ → ℝ) (k : ℕ) :
    walk I b ∅ (2*(k+1)) ≤
      (2*(k : ℝ)+1)*variance I b * walk I b ∅ (2*k) := by
  rw [Nat.mul_succ,show 2*k+2 = 2*k+1+1 by omega,walk_step,variance,
    mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h := walk_erase b hi (2*k) (empty_subset I) (notMem_empty i)
  push_cast at h
  rw [flip_out (notMem_empty i)]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [← sq_abs (b i)]
  exact le_of_eq (by ring)

lemma even_induction (I : Finset ℕ) (b : ℕ → ℝ) (k : ℕ) :
    walk I b ∅ (2*k) ≤ pairings k * variance I b ^ k := by
  induction k with
  | zero => simp [pairings,walk_zero b (empty_subset I)]
  | succ k ih =>
    have h : 0 ≤ variance I b := sum_nonneg fun _ _ => sq_nonneg _
    refine (pairing_step I b k).trans ((mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ (2*(k : ℝ)+1)*variance I b)).trans ?_)
    unfold pairings
    rw [prod_range_succ,pow_succ]
    exact le_of_eq (by ring)

lemma pairing_bound (k : ℕ) : pairings k ≤ (2*(k : ℝ))^k := by
  have h := prod_le_prod (s := range k) (f := fun j : ℕ => 2*(j : ℝ)+1)
    (g := fun _ => 2*(k : ℝ)) (fun _ _ => by positivity) (by
      intro j hj
      have g : (j : ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
      linarith)
  simpa [pairings] using h

variable {Ω : Type*} {s : Finset Ω} {I : Finset ℕ} {x : ℕ → Ω → ℝ} {β : ℝ}

/-- The full decomposition including an arbitrary moment order and k = 0. -/
theorem even_moment (hs : s.Nonempty) (hx : Signed s I x) (hb : 0 ≤ β)
    (b : ℕ → ℝ) (k : ℕ) (hm : Mixed s I x (2*k) β) :
    avg s (fun p => score I b x p ^ (2*k)) ≤
      pairings k * variance I b ^ k + β * mass I b ^ (2*k) := by
  have comp := mixed_comparison hs hx hb hm b (2*k) (empty_subset I) (by simp)
  have est := (le_abs_self _).trans ((cube_majorant b (2*k) (empty_subset I)).trans
    (even_induction I b k))
  rw [← mixed_empty]
  unfold mass
  linarith only [(abs_le.mp comp).2,est]

theorem power_moment (hs : s.Nonempty) (hx : Signed s I x) (hb : 0 ≤ β)
    (b : ℕ → ℝ) (k : ℕ) (hm : Mixed s I x (2*k) β) :
    avg s (fun p => score I b x p ^ (2*k)) ≤
      (2 * k * variance I b)^k + β * mass I b ^ (2*k) := by
  refine (even_moment hs hx hb b k hm).trans (add_le_add ?_ le_rfl)
  have h : 0 ≤ variance I b := sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pairing_bound k) (pow_nonneg h _)

end Twist
