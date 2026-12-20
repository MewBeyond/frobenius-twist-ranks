import Twists.Bumps

open Real Finset

namespace Twist

def InWindow (s : Finset ℕ) (X H : ℝ) : Prop :=
  ∀ p ∈ s, Nat.Prime p ∧ X < p ∧ (p : ℝ) ≤ X+H

noncomputable def logCount (s : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ s.filter (fun i : ℕ => (i : ℝ) ≤ t), log i

variable {s : Finset ℕ} {X H T h y : ℝ}

lemma InWindow.sub {r : Finset ℕ} (hs : InWindow s X H) (hr : r ⊆ s) :
    InWindow r X H := fun p hp => hs p (hr hp)

lemma InWindow.logs (hs : InWindow s (exp T) H) (hT : 1 ≤ T)
    (hH : H ≤ exp T) {i : ℕ} (hi : i ∈ s) : T ≤ log i ∧ log i ≤ 2*T := by
  obtain ⟨_,h,h'⟩ := hs i hi
  have k := log_le_log (exp_pos T) h.le
  rw [log_exp] at k
  have l := log_le_log ((exp_pos T).trans h)
    (show (i : ℝ) ≤ 2 * exp T by linarith)
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at l
  exact ⟨k,by linarith [logTwoUpper]⟩

lemma one_integer {t : ℝ} (hi : ∀ i ∈ s, t < i ∧ (i : ℝ) ≤ t+1) :
    s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i h j hj
  have a : (i : ℝ) < j + 1 := by linarith [hi i h, hi j hj]
  have b : (j : ℝ) < i + 1 := by linarith [hi i h, hi j hj]
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast a))
    (Nat.le_of_lt_succ (by exact_mod_cast b))

lemma InWindow.edge (hs : InWindow s (exp T) H) (hT : 1 ≤ T) (hH : H ≤ exp T)
    (t : ℝ) : (∑ i ∈ s.filter (fun i : ℕ => t < i ∧ (i : ℝ) ≤ t+1), log i) ≤ 2*T := by
  let r := s.filter fun i : ℕ => t < i ∧ (i : ℝ) ≤ t+1
  have hc : (r.card : ℝ) ≤ 1 := by
    exact_mod_cast one_integer (s := r) (t := t) fun _ h => (mem_filter.mp h).2
  calc
    _ ≤ ∑ _ ∈ r, 2*T := sum_le_sum fun _ h => (hs.logs hT hH (mem_filter.mp h).1).2
    _ ≤ 2*T := by rw [sum_const,nsmul_eq_mul]; nlinarith

lemma InWindow.tiny (hs : InWindow s (exp T) H) (hT : 1 ≤ T)
    (hH : H ≤ exp T) (hh : h ≤ 1) :
    0 ≤ logCount s (exp T+h) ∧ logCount s (exp T+h) ≤ 2*T := by
  constructor
  · exact sum_nonneg fun i hi => logPrime (hs i (mem_filter.mp hi).1).1
  · apply le_trans _ (hs.edge hT hH (exp T))
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨his,hih⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨his,(hs i his).2.1,by linarith⟩
    · exact fun i hi _ => logPrime (hs i (mem_filter.mp hi).1).1

end Twist
