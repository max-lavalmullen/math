import MathProofs.WassersteinEuclideanGraphChart
import MathProofs.WassersteinCanonicalGreenZeroDirichlet
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Actual canonical Green: the localized graph-sheared weak equation
holds for every zero-Dirichlet graph test, not only interior smooth tests. -/
open Set Filter Metric MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

def chartEnergyCoefficient (C : E ≃ₜ E) (x : E) : E →L[ℝ] E :=
  (fderiv ℝ C.symm (C x)).comp (chartFiber C.symm (C x))

theorem chartEnergyCoefficient_inner (C : E ≃ₜ E) (x a b : E) :
    inner ℝ (chartEnergyCoefficient C x a) b =
      inner ℝ (chartFiber C.symm (C x) a) (chartFiber C.symm (C x) b) := by
  unfold chartEnergyCoefficient
  rw [ContinuousLinearMap.comp_apply]
  exact (adjoint_inner_right _ _ _).symm

theorem chartEnergyCoefficient_coercive (C : E ≃ₜ E)
    (cs : ContDiff ℝ ∞ (C : E → E)) (is : ContDiff ℝ ∞ (C.symm : E → E))
    {B : ℝ} (B0 : 0 < B) (db : ∀ x, ‖fderiv ℝ C x‖ ≤ B) (x w : E) :
    ‖w‖^2 / B^2 ≤ inner ℝ (chartEnergyCoefficient C x w) w := by
  have c := chartFiber_cancel C.symm is cs (C x) w
  rw [C.symm_apply_apply] at c
  change chartFiber C x (chartFiber C.symm (C x) w) = w at c
  have b := chartFiber_bound db x (chartFiber C.symm (C x) w)
  rw [c] at b
  rw [chartEnergyCoefficient_inner,real_inner_self_eq_norm_sq,div_le_iff₀ (sq_pos_of_pos B0)]
  simpa only [mul_pow,mul_comm] using pow_le_pow_left₀ (norm_nonneg _) b 2

theorem chartEnergyCoefficient_bound (C : E ≃ₜ E) {B : ℝ}
    (hi : ∀ x, ‖fderiv ℝ C.symm x‖ ≤ B) (x : E) :
    ‖chartEnergyCoefficient C x‖ ≤ B^2 := by
  unfold chartEnergyCoefficient
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hB := (norm_nonneg _).trans (hi (C x))
  rw [show ‖chartFiber C.symm (C x)‖ = ‖fderiv ℝ C.symm (C x)‖ by simp [chartFiber]]
  simpa [pow_two] using mul_le_mul (hi (C x)) (hi (C x)) (norm_nonneg _) hB

theorem chartEnergyCoefficient_l2 (C : E ≃ₜ E)
    (is : ContDiff ℝ ∞ (C.symm : E → E)) {B : ℝ}
    (hi : ∀ x, ‖fderiv ℝ C.symm x‖ ≤ B) (v : Lp E 2 ℒ) :
    ∃ F : Lp E 2 ℒ, ⇑F =ᵐ[ℒ] fun x => chartEnergyCoefficient C x (v x) := by
  have I : Continuous (fun x : E => fderiv ℝ C.symm (C x)) :=
    (is.continuous_fderiv (by simp)).comp C.continuous
  have J : Continuous (fun x : E => chartFiber C.symm (C x)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp I
  have K : Continuous (chartEnergyCoefficient C) := I.clm_comp J
  let M : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E).flip
  have M' (f : Lp E 2 ℒ) :
      AEStronglyMeasurable (fun x => chartEnergyCoefficient C x (f x)) ℒ :=
    M.aestronglyMeasurable_comp₂ (μ := ℒ) (f := chartEnergyCoefficient C)
      (g := ⇑f) K.aestronglyMeasurable (Lp.aestronglyMeasurable f)
  have N (x w : E) : ‖chartEnergyCoefficient C x w‖ ≤ B^2 * ‖w‖ :=
    ((chartEnergyCoefficient C x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (chartEnergyCoefficient_bound C hi x) (norm_nonneg _))
  exact ⟨boundedFiberLp (chartEnergyCoefficient C) M' N v,
    boundedFiberLp_coe (chartEnergyCoefficient C) M' N v⟩

set_option maxHeartbeats 1250000 in
theorem canonicalGreen_flattened_all_tests
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L)
    {D : Set E} (hD : MeasurableSet D)
    (loc : D ⊆ (euclideanGraphChart i g gs.continuous) ⁻¹' (Ω \ closedBall (p:E) s)) :
    let C := euclideanGraphChart i g gs.continuous
    ∃ v : zeroDirichletGraph (C ⁻¹' Ω),
      (canonicalGreenCandidate oΩ κ p ∘ C) =ᵐ[(ℒ).restrict D] (⇑v.val.1) ∧
      (fun x => chartFiber C x (gradient (canonicalGreenCandidate oΩ κ p) (C x))) =ᵐ[(ℒ).restrict D]
        (⇑v.val.2) ∧
      ∀ t : zeroDirichletGraph D,
        ∫ x, inner ℝ (chartEnergyCoefficient C x (v.val.2 x)) (t.val.2 x) ∂ℒ = 0 := by
  let C := euclideanGraphChart i g gs.continuous
  change ∃ v : zeroDirichletGraph (C ⁻¹' Ω), _
  let Q := closedBall (p:E) s
  have hQ : MeasurableSet Q := isClosed_closedBall.measurableSet
  have hV := oΩ.measurableSet.diff hQ
  obtain ⟨b,hb,hG,hw⟩ := canonicalGreenCandidate_boundary_zeroDirichlet_gradient
    oΩ bΩ R0 sub κ rep hd p s0 inside
  obtain ⟨B,bn,bi⟩ := euclideanGraphChart_bounded_derivatives i gs hL
  obtain ⟨cs,is⟩ := euclideanGraphChart_smooth i gs
  have cm := euclideanGraphChart_measure i g gs.continuous
  obtain ⟨v,vs,vg,vw⟩ := weakDirichlet_chart_all_tests C cs is cm bn bi hQ hD loc b hw
  have S := cm.quasiMeasurePreserving.ae ((ae_restrict_iff' hV).mp hb)
  have G := cm.quasiMeasurePreserving.ae ((ae_restrict_iff' hV).mp hG)
  refine ⟨v,?_,?_,?_⟩
  · filter_upwards [ae_mono Measure.restrict_le_self S,ae_mono Measure.restrict_le_self vs,
      ae_restrict_mem hD] with x hx hy hd
    exact (hx (loc hd)).trans hy.symm
  · filter_upwards [ae_mono Measure.restrict_le_self G,ae_mono Measure.restrict_le_self vg,
      ae_restrict_mem hD] with x hx hy hd
    exact (congrArg (chartFiber C x) (hx (loc hd))).trans hy.symm
  · intro t
    simp_rw [chartEnergyCoefficient_inner]
    exact vw t

#print axioms canonicalGreen_flattened_all_tests
#print axioms chartEnergyCoefficient_coercive
end
end WassersteinHarmonicMapUniqueness
