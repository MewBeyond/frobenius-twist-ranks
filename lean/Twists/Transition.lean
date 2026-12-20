import Twists.Bumps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Real

namespace Twist

noncomputable def transition (x : ℝ) := smoothTransition (3/2-4*x)

lemma transition_symmetry (x : ℝ) : smoothTransition x + smoothTransition (1-x) = 1 := by
  unfold smoothTransition
  rw [sub_sub_cancel,add_comm (expNegInvGlue (1-x)),← add_div]
  exact div_self (smoothTransition.pos_denom x).ne'

theorem transition_cut : Cut transition := by
  refine ⟨fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,
    fun _ h => smoothTransition.one_of_one_le (by linarith),
    fun _ h => smoothTransition.zero_of_nonpos (by linarith),?_⟩
  intro v
  unfold transition
  rw [show 3/2-4*(1/2-v) = 1-(3/2-4*v) by ring]
  exact transition_symmetry _

lemma transition_smooth (n : ℕ) : ContDiff ℝ n transition := by
  unfold transition
  exact smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma transition_antitone : Antitone transition := by
  intro x y h
  apply smoothTransition.monotone
  linarith only [h]

lemma tests_smooth {f : ℝ → ℝ} {c : ℝ} (h : Test transition f c) (n : ℕ) :
    ContDiff ℝ n f := by
  have m := transition_smooth n
  have u : ContDiff ℝ n (fun x : ℝ => 1-x) := contDiff_const.sub contDiff_id
  have g : ContDiff ℝ n (bump transition) :=
    m.sub (m.comp (contDiff_const.mul contDiff_id))
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact (contDiff_const.sub m).sub (m.comp u)
  · exact g
  · exact g.comp u

lemma Cut.support {ψ f : ℝ → ℝ} {c : ℝ} (q : Cut ψ) (h : Test ψ f c) :
    Function.support f ⊆ Set.Icc (1/16) (15/16) := by
  have z (x : ℝ) (hx : x < 1/16 ∨ 15/16 < x) : bump ψ x = 0 := by
    unfold bump
    rcases hx with j|j
    · rw [q.left _ (by linarith),q.left _ (by linarith),sub_self]
    · rw [q.right _ (by linarith),q.right _ (by linarith),sub_self]
  intro x hx
  change f x ≠ 0 at hx
  by_contra h₀
  have t : x < 1/16 ∨ 15/16 < x :=
    not_and_or.mp h₀ |>.imp lt_of_not_ge lt_of_not_ge
  apply hx
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · unfold middle
    rcases t with m|m
    · rw [q.left x (by linarith),q.right _ (by linarith),sub_self,sub_zero]
    · rw [q.right x (by linarith),q.left _ (by linarith),sub_zero,sub_self]
  · exact z _ t
  · exact z _ (by rcases t with m|m
                  · right; linarith
                  · left; linarith)

end Twist
