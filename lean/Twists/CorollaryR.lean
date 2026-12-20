import Twists.TestIntegrals
import Twists.Window

open Real

namespace Twist

/-- The relative length formulation over the rational field, restricted
to intervals lying in the window, with a cost depending on the test. -/
def SmoothEstimate (w : Window) (A : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ F, w.fields F → ∀ f : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n f) →
    HasCompactSupport f → tsupport f ⊆ Set.Ioo 0 1 →
    ∀ x η : ℝ, 2 ≤ x → 0 < η → η ≤ 1 → exp w.T ≤ x → x + η*x ≤ exp w.T + w.H →
      |weighted F.primes f x (η*x) / F.density - η*x*(∫ t in (0 : ℝ)..1, f t)| ≤
        A f * √x * (log (2 * (F.disc : ℝ)) + F.degree * log (1/η))

noncomputable def testCost (A : (ℝ → ℝ) → ℝ) :=
  max (A (middle transition)) (max (A (bump transition)) (A (mirror transition)))

def CorollaryR (P : Params) (w : Window) : Prop :=
  ∃ A, SmoothEstimate w A ∧ testCost A ≤ P.K

theorem cost_bound {f : ℝ → ℝ} {c : ℝ} (h : Test transition f c)
    (A : (ℝ → ℝ) → ℝ) : A f ≤ testCost A := by
  unfold testCost
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem CorollaryR.specialize {P : Params} {w : Window} (r : CorollaryR P w) :
    Window.Chebotarev P w := by
  obtain ⟨A,a,k⟩ := r
  refine ⟨transition,transition_cut,?_⟩
  intro F hF f c hf x y hx ht hy hu hl
  have px : 0 < x := by linarith only [hx]
  have s := transition_cut.support hf
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc s
  have hs : tsupport f ⊆ Set.Ioo 0 1 := by
    apply (closure_minimal s isClosed_Icc).trans
    exact Set.Icc_subset_Ioo (by norm_num) (by norm_num)
  have h := a F hF f (tests_smooth hf) hc hs x (y/x) hx (div_pos hy px)
    ((div_le_one px).mpr hu) ht (by rwa [div_mul_cancel₀ _ px.ne'])
  have e := test_integral transition_cut (transition_smooth 1).continuous hf
  rw [div_mul_cancel₀ _ px.ne',e,one_div,inv_div] at h
  apply h.trans
  have ld : 0 ≤ log (2 * (F.disc : ℝ)) := by
    simpa using log_natCast_nonneg (2 * F.disc)
  have l := log_nonneg ((one_le_div hy).mpr hu)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((cost_bound hf A).trans k) (sqrt_nonneg x))
    (add_nonneg ld (mul_nonneg (Nat.cast_nonneg _) l))

end Twist
