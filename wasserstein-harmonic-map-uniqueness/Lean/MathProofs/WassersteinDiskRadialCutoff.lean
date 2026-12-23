import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinEntropyTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Genuine interior smooth disk cutoffs and their exact transition band. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def unitBallDepth (x : E) : ℝ := 1-‖x‖^2

def unitBallRadialCutoff (δ : ℝ) (x : E) : ℝ :=
  sourceEntropyTransition δ (unitBallDepth x)

theorem unitBallRadialCutoff_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (unitBallRadialCutoff (d:=d) δ) :=
  (sourceEntropyTransition_smooth δ).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem unitBallDepth_pos_iff (x : E) :
    0 < unitBallDepth x ↔ x ∈ Metric.ball (0:E) 1 := by
  simp only [unitBallDepth,Metric.mem_ball,dist_zero_right,sub_pos]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

theorem unitBallRadialCutoff_support {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (unitBallRadialCutoff (d:=d) δ) ∧
      tsupport (unitBallRadialCutoff (d:=d) δ) ⊆ Metric.ball (0:E) 1 := by
  have hd : Continuous (unitBallDepth (d:=d)) := continuous_const.sub (continuous_norm.pow 2)
  have H : tsupport (unitBallRadialCutoff (d:=d) δ) ⊆ {x | δ ≤ unitBallDepth x} := by
    apply closure_minimal _ (isClosed_le continuous_const hd)
    intro x hx
    by_contra h
    exact hx (sourceEntropyTransition_zero hδ (le_of_not_ge h))
  have ss : tsupport (unitBallRadialCutoff (d:=d) δ) ⊆ Metric.ball (0:E) 1 :=
    fun x hx ↦ (unitBallDepth_pos_iff x).mp (hδ.trans_le (H hx))
  exact ⟨(isCompact_closedBall (0:E) 1).of_isClosed_subset (isClosed_tsupport _)
    (ss.trans Metric.ball_subset_closedBall),ss⟩

theorem unitBallRadialCutoff_gradient (δ : ℝ) (x : E) :
    gradient (unitBallRadialCutoff δ) x =
      (-2 * deriv (sourceEntropyTransition δ) (unitBallDepth x)) • x := by
  apply ext_inner_right ℝ
  intro y
  rw [gradient_inner_eq_fderiv,real_inner_smul_left]
  have hdif : Differentiable ℝ (unitBallDepth (d:=d)) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ) : ContDiff ℝ 1 (unitBallDepth (d:=d))).differentiable le_rfl
  have di : Differentiable ℝ (sourceEntropyTransition δ) :=
    (sourceEntropyTransition_smooth δ).differentiable (by simp)
  change fderiv ℝ (sourceEntropyTransition δ ∘ unitBallDepth) x y = _
  rw [fderiv_comp x (di _) (hdif x),ContinuousLinearMap.comp_apply,
    fderiv_eq_deriv_mul]
  have hd : fderiv ℝ unitBallDepth x y = -2 * inner ℝ x y := by
    have hd0 : (fun x : E ↦ ‖x‖^2) = fun x ↦ inner ℝ x x := by
      funext z; exact (real_inner_self_eq_norm_sq z).symm
    unfold unitBallDepth
    rw [fderiv_const_sub, ContinuousLinearMap.neg_apply,hd0]
    have h := fderiv_inner_apply ℝ (x:=x) (f:=fun z : E ↦ z) (g:=fun z : E ↦ z)
      differentiableAt_id differentiableAt_id y
    change fderiv ℝ (fun z : E ↦ inner ℝ z z) x y = _ at h
    rw [h]
    rw [show (fun z : E ↦ z) = _root_.id from rfl, fderiv_id, ContinuousLinearMap.id_apply]
    rw [show inner ℝ y x = inner ℝ x y from real_inner_comm _ _]
    ring
  rw [hd]
  ring

theorem unitBallRadialCutoff_grad_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ x : E,
      ‖gradient (unitBallRadialCutoff δ) x‖ ≤
        {x : E | 0 < unitBallDepth x ∧ unitBallDepth x ≤ 2*δ}.indicator (fun _ ↦ K/δ) x := by
  obtain ⟨K,hK,b⟩ := sourceEntropyTransition_deriv_bounded
  refine ⟨2*K,by positivity,fun δ hδ x ↦ ?_⟩
  rw [unitBallRadialCutoff_gradient]
  by_cases h : x ∈ {x : E | 0 < unitBallDepth x ∧ unitBallDepth x ≤ 2*δ}
  · rw [indicator_of_mem h,norm_smul,Real.norm_eq_abs,abs_mul]
    have nx : ‖x‖ ≤ 1 := by
      have bx := (unitBallDepth_pos_iff x).mp h.1
      exact (by simpa only [Metric.mem_ball,dist_zero_right] using bx : ‖x‖ < (1:ℝ)).le
    calc
      _ ≤ (|-2| * (K/δ)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (b δ hδ _).1 (abs_nonneg _)) nx
          (norm_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg hK hδ.le))
      _ = _ := by norm_num; ring
  · rw [indicator_of_notMem h]
    have dz : deriv (sourceEntropyTransition δ) (unitBallDepth x) = 0 := by
      by_cases hp : 0 < unitBallDepth x
      · exact (b δ hδ _).2 (lt_of_not_ge (fun hn ↦ h ⟨hp,hn⟩))
      · rw [sourceEntropyTransition_deriv,
          smoothTransition_deriv_zero_left (show unitBallDepth x/δ-1 < 0 from by
            have dd := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) hδ.le
            linarith), zero_div]
    simp [dz]

#print axioms unitBallRadialCutoff_smooth
#print axioms unitBallRadialCutoff_support
#print axioms unitBallRadialCutoff_gradient
#print axioms unitBallRadialCutoff_grad_bound
end
end WassersteinHarmonicMapUniqueness
