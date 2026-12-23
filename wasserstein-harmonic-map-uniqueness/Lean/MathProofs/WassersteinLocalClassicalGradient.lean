import MathProofs.WassersteinEuclideanWeakPoisson
import MathProofs.WassersteinSmoothPlateau
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Local smoothness suffices for a function whose closed support is inside
the open set. This also applies to compositions with compact phase tests. -/
theorem contDiff_of_open_of_tsupport {U : Set E} (oU : IsOpen U) {n : WithTop ℕ∞}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : E → Y} (ud : ContDiffOn ℝ n u U) (S : tsupport u ⊆ U) : ContDiff ℝ n u := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (ud x hx).contDiffAt (oU.mem_nhds hx)
  · have hn : (tsupport u)ᶜ ∈ 𝓝 x := (isClosed_tsupport u).isOpen_compl.mem_nhds (fun h ↦ hx (S h))
    exact contDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset hn fun y hy ↦
      show u y = 0 from image_eq_zero_of_notMem_tsupport hy)

theorem local_smooth_weakDirectionalDerivative {U : Set E} (oU : IsOpen U)
    {u : E → ℝ} (ud : ContDiffOn ℝ 1 u U) (e : E) :
    weakDirectionalDerivative μ U e u (fun x ↦ fderiv ℝ u x e) := by
  intro ψ ps pc pS
  obtain ⟨δ,d0,D⟩ := pc.isCompact.exists_cthickening_subset_open oU pS
  obtain ⟨χ,χs,χc,χS,_,χ1⟩ := compact_exists_smooth_plateau pc.isCompact.cthickening oU D
  let v (x : E) := χ x * u x
  have V : tsupport v ⊆ tsupport χ :=
    closure_mono (fun x hx hz ↦ hx (show v x = 0 by simp [v,show χ x = 0 from hz]))
  have vs : ContDiff ℝ 1 v :=
    contDiff_of_open_of_tsupport oU ((contDiff_infty.mp χs 1).contDiffOn.mul ud)
      (V.trans χS)
  have vc : HasCompactSupport v := χc.isCompact.of_isClosed_subset (isClosed_tsupport _) V
  have E0 (x : E) (hx : x ∈ tsupport ψ) : v =ᶠ[𝓝 x] u := by
    have H : Metric.thickening δ (tsupport ψ) ∈ 𝓝 x :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening d0 _ hx)
    exact Filter.mem_of_superset H (fun y hy ↦ by
      change χ y * u y = u y
      rw [χ1 y
      (Metric.thickening_subset_cthickening _ _ hy),one_mul])
  let Dψ (x : E) := fderiv ℝ ψ x e
  let Dv (x : E) := fderiv ℝ v x e
  have cdψ : Continuous Dψ := (ps.continuous_fderiv (by simp)).clm_apply continuous_const
  have cdv : Continuous Dv := (vs.continuous_fderiv le_rfl).clm_apply continuous_const
  have A : Integrable (fun x ↦ Dv x * ψ x) μ :=
    (cdv.mul ps.continuous).integrable_of_hasCompactSupport pc.mul_left
  have B : Integrable (fun x ↦ v x * Dψ x) μ :=
    (vs.continuous.mul cdψ).integrable_of_hasCompactSupport vc.mul_right
  have C : Integrable (fun x ↦ v x * ψ x) μ :=
    (vs.continuous.mul ps.continuous).integrable_of_hasCompactSupport pc.mul_left
  have J := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable A B C
    (vs.differentiable le_rfl) (ps.differentiable (by simp))
  have L (x : E) : v x * Dψ x = u x * Dψ x := by
    by_cases hx : x ∈ tsupport ψ
    · rw [(E0 x hx).eq_of_nhds]
    · simp [Dψ, fderiv_of_notMem_tsupport ℝ hx]
  have R (x : E) : Dv x * ψ x = fderiv ℝ u x e * ψ x := by
    by_cases hx : x ∈ tsupport ψ
    · rw [show Dv x = fderiv ℝ u x e from congrArg (fun A : E →L[ℝ] ℝ ↦ A e)
        ((E0 x hx).fderiv_eq)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  change (∫ x, v x * Dψ x ∂μ) = -(∫ x, Dv x * ψ x ∂μ) at J
  rw [integral_congr_ae (ae_of_all _ L),integral_congr_ae (ae_of_all _ R)] at J
  exact J

theorem weakDirectionalDerivative_eq_local_classical {U : Set E} (oU : IsOpen U)
    {u v g : E → ℝ} (ud : ContDiffOn ℝ 1 u U)
    (agree : u =ᵐ[μ.restrict U] v) (gi : LocallyIntegrable g μ)
    (e : E) (w : weakDirectionalDerivative μ U e v g) :
    (fun x ↦ fderiv ℝ u x e) =ᵐ[μ.restrict U] g := by
  let h (x : E) := fderiv ℝ u x e
  have hd : ContinuousOn h U := ((ud.continuousOn_fderiv_of_isOpen oU le_rfl).clm_apply continuousOn_const)
  let f (x : E) := h x - g x
  have fi : LocallyIntegrableOn f U μ := (hd.locallyIntegrableOn oU.measurableSet).sub (gi.locallyIntegrableOn U)
  suffices Z : ∀ᵐ x ∂μ, x ∈ U → f x = 0 by
    filter_upwards [(ae_restrict_iff' oU.measurableSet).mpr Z] with x hx
    exact sub_eq_zero.mp hx
  apply oU.ae_eq_zero_of_integral_contDiff_smul_eq_zero fi
  intro ψ ps pc pS
  have E : (∫ y, u y * fderiv ℝ ψ y e ∂μ) = ∫ y, v y * fderiv ℝ ψ y e ∂μ := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' oU.measurableSet).mp agree] with x hx
    by_cases A : x ∈ U
    · rw [hx A]
    · simp [fderiv_of_notMem_tsupport ℝ (fun z ↦ A (pS z))]
  have W := local_smooth_weakDirectionalDerivative (μ:=μ) oU ud e ψ ps pc pS
  rw [E, w ψ ps pc pS, neg_inj] at W
  have hI : Integrable (fun x ↦ ψ x • h x) μ := by
    apply (show Continuous (fun x ↦ ψ x * h x) from
      (contDiff_of_open_of_tsupport oU (n:=0) ?_ ?_).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right pc)
    · exact contDiffOn_zero.mpr (ps.continuous.continuousOn.mul hd)
    · apply Subset.trans (closure_mono ?_) pS
      intro x hx hz
      exact hx (show ψ x * h x = 0 by rw [show ψ x = 0 from hz,zero_mul])
  have gI : Integrable (fun x ↦ ψ x • g x) μ :=
    gi.integrable_smul_left_of_hasCompactSupport ps.continuous pc
  simp_rw [f,smul_sub]
  rw [integral_sub hI gI]
  apply sub_eq_zero.mpr
  calc
    _ = ∫ x, h x * ψ x ∂μ := integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    _ = ∫ x, g x * ψ x ∂μ := W.symm
    _ = _ := integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

theorem weakDirectionalDerivative_eq_local_classical_of_integrableOn {U : Set E} (oU : IsOpen U)
    {u v g : E → ℝ} (ud : ContDiffOn ℝ 1 u U)
    (agree : u =ᵐ[μ.restrict U] v) (gi : IntegrableOn g U μ)
    (e : E) (w : weakDirectionalDerivative μ U e v g) :
    (fun x ↦ fderiv ℝ u x e) =ᵐ[μ.restrict U] g := by
  let t := U.indicator g
  have ti : Integrable t μ := (integrable_indicator_iff oU.measurableSet).mpr gi
  have wt : weakDirectionalDerivative μ U e v t := by
    intro ψ ps pc pS
    rw [w ψ ps pc pS]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ U
    · simp [t,hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (pS h))]
  refine (weakDirectionalDerivative_eq_local_classical oU ud agree ti.locallyIntegrable e wt).trans ?_
  filter_upwards [ae_restrict_mem oU.measurableSet] with x hx
  exact indicator_of_mem hx _

#print axioms weakDirectionalDerivative_eq_local_classical_of_integrableOn
#print axioms contDiff_of_open_of_tsupport
#print axioms local_smooth_weakDirectionalDerivative
#print axioms weakDirectionalDerivative_eq_local_classical
end
end WassersteinHarmonicMapUniqueness
