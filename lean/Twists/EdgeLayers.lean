import Twists.ShiftLogs

open Finset Real Filter

namespace Twist
namespace Band

variable {P : Params} {K c A : ℝ}

lemma geometric_majorant (hc : 0 ≤ c) (h : Saving P K c A) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (s : Finset ℕ) (r : ℕ → ℕ), s.Nonempty →
      (∀ R : ℝ, 2 ≤ R → tail s r R ≤ edge P K R) →
      ∀ j : ℕ, weight P c A j * tail s r j ≤ M * exp (-1)^j := by
  obtain ⟨U,g⟩ := eventually_atTop.mp h
  obtain ⟨m,hm⟩ := exists_nat_gt (max 3 U)
  let f : ℕ → ℝ := fun i => weight P c A i * exp i
  have z (i : ℕ) : 0 ≤ f i := (mul_pos (exp_pos _) (exp_pos _)).le
  let M := 1 + ∑ i ∈ range m, f i
  have a : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun i _ => z i)
  refine ⟨M,a,?_⟩
  intro s r hs u j
  have b : 0 < weight P c A j := exp_pos _
  rw [← exp_nat_mul,mul_neg_one]
  rcases lt_or_ge j m with small|large
  · have e := single_le_sum (s := range m) (f := f) (fun i _ => z i) (mem_range.mpr small)
    apply (mul_le_of_le_one_right b.le (prob_unit hs _)).trans
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact e.trans (le_add_of_nonneg_left zero_le_one)
  · have q := hm.le.trans (by exact_mod_cast large : (m:ℝ) ≤ j)
    obtain ⟨hj,v⟩ := max_le_iff.mp q
    exact (mul_le_mul_of_nonneg_left (u j (by linarith only [hj])) b.le).trans
      ((paid hj hc (g _ v)).trans (le_mul_of_one_le_left (exp_pos _).le a))

theorem integrate (hc : 0 ≤ c) (h : Saving P K c A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (r : ℕ → ℕ), s.Nonempty →
      (∀ R : ℝ, 2 ≤ R → tail s r R ≤ edge P K R) →
      avg s (fun p => weight P c A (r p)) ≤ C := by
  obtain ⟨M,pm,g⟩ := geometric_majorant hc h
  have p := zero_lt_one.trans_le pm
  have u : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have e := sub_pos.mpr u
  refine ⟨M*(1/(1-exp (-1))),by positivity,?_⟩
  intro s r hs v
  have n : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  let W : ℕ → ℝ := fun j => weight P c A j
  change (∑ i ∈ s, W (r i)) / (s.card:ℝ) ≤ _
  rw [finite_summation,sum_div]
  refine (sum_le_sum (s := range (s.sup r + 1)) (g := fun j => M*exp (-1)^j)
    (fun j _ => ?_)).trans ?_
  · rw [mul_div_assoc,← tail_card]
    refine (mul_le_mul_of_nonneg_right (deltaBound (g := W) (fun _ => (exp_pos _).le) j)
      ?_).trans (g s r hs v j)
    rw [tail_card]
    positivity
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geometricBound (exp_pos _).le u _) p.le

end Band
end Twist
