import MathProofs.WassersteinPhaseFiberL2
import MathProofs.WassersteinSingularDiskKinetic
import MathProofs.WassersteinSquareMoment
import MathProofs.WassersteinPhaseMixture
import MathProofs.WassersteinGaussianFisherCompact

/-! Boundary tests for an actual finite-action velocity. Source tests have
unrestricted ambient support; the resulting distribution is not an interior
continuity test. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000
local notation "E" => SourceEuclidean 2
local notation "C" => Coord 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)
local notation "ℒ" => (volume : Measure E)
local notation "ρ" => (Measure.restrict ℒ Ω)
local notation "μ" => (Measure.restrict (volume : Measure C) D)
local notation "S" => unitTargetSquare

theorem disk_finite_volume : volume D < ⊤ := by
  have H := disk_coordinate_restrict_measurePreserving.map_eq
  have Q := congrArg (fun m : Measure E ↦ m univ) H
  change Measure.map T μ univ = ρ univ at Q
  rw [Measure.map_apply (T).continuous.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ] at Q
  change (volume : Measure C) D < ⊤
  rw [Q]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0:E) 1).measure_lt_top

def diskMoment (κ : Kernel C C) (j : Fin 2) (x : C) : ℝ := ∫ y, (y j)^2 ∂κ x

def diskMomentFlux (κ : Kernel C C) (v : Fin 2 → Phase 2 2 → C)
    (i j : Fin 2) (x : C) : ℝ := ∫ y, 2*y j*v i (x,y) j ∂κ x

theorem disk_moment_memLp (κ : Kernel C C) [IsMarkovKernel κ]
    (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0) (j : Fin 2) : MemLp (diskMoment κ j) 2 μ := by
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact disk_finite_volume⟩
  have M : Measurable (diskMoment κ j) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ) (f:=fun (_ : C) y ↦ (y j)^2)
      ((measurable_pi_apply j).comp measurable_snd |>.pow_const 2).stronglyMeasurable).measurable
  apply MemLp.of_bound M.aestronglyMeasurable 1
  filter_upwards [cs] with x hx
  have ys : ∀ᵐ y ∂κ x, y ∈ S := ae_iff.mpr hx
  have l := compact_support_coordinate_memLp (κ x) (show IsCompact S from isCompact_Icc) hx j
  have J := (memLp_two_iff_integrable_sq l.aestronglyMeasurable).mp l
  unfold diskMoment
  have N : 0 ≤ ∫ y : C, (y j)^2 ∂κ x := integral_nonneg (fun y ↦ sq_nonneg (y j))
  rw [Real.norm_of_nonneg N]
  simpa using integral_mono_ae J (integrable_const (1:ℝ)) (ys.mono fun y h ↦ by
    have a : (-1:ℝ) ≤ y j := h.1 j
    have b : y j ≤ 1 := h.2 j
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)])

theorem disk_phase_square_flux_memLp {κ : Kernel C C} [IsMarkovKernel κ]
    {v : Fin 2 → Phase 2 2 → C} (hv : AdmissibleVelocity D κ v)
    (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0) (i j : Fin 2) :
    MemLp (fun p : Phase 2 2 ↦ 2*p.2 j*v i p j) 2 (phaseMeasure D κ) := by
  have hφ : ∀ᵐ p ∂phaseMeasure D κ, p.2 ∈ S :=
    Measure.ae_compProd_of_ae_ae (isClosed_Icc.measurableSet.preimage measurable_snd)
      (cs.mono fun x hx ↦ ae_iff.mpr hx)
  have v₂ := admissible_coordinate_memLp hv i j
  refine (v₂.norm.const_mul 2).mono' ?_ ?_
  · exact ((((measurable_pi_apply j).comp measurable_snd).const_mul (2:ℝ)).aemeasurable.mul
      ((measurable_pi_apply j).comp_aemeasurable (hv.1 i).aemeasurable)).aestronglyMeasurable
  · filter_upwards [hφ] with p hp
    have a : (-1:ℝ) ≤ p.2 j := hp.1 j
    have b : p.2 j ≤ 1 := hp.2 j
    have h : |p.2 j| ≤ 1 := abs_le.mpr ⟨a,b⟩
    change ‖2*p.2 j*v i p j‖ ≤ 2*‖v i p j‖
    simp only [Real.norm_eq_abs,abs_mul,show |(2:ℝ)| = 2 by norm_num]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (abs_nonneg (v i p j))]

theorem disk_momentFlux_memLp {κ : Kernel C C} [IsMarkovKernel κ]
    {v : Fin 2 → Phase 2 2 → C} (hv : AdmissibleVelocity D κ v)
    (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0) (i j : Fin 2) :
    MemLp (diskMomentFlux κ v i j) 2 μ := by
  haveI := phaseFinite D κ disk_finite_volume
  change MemLp (fun x : C ↦ ∫ y,2*y j*v i (x,y) j ∂κ x) 2 μ
  exact integral_fiber_memLp_two (U:=D) (κ:=κ) (F:=fun p : Phase 2 2 ↦ 2*p.2 j*v i p j)
    (disk_phase_square_flux_memLp hv cs i j)

/-- Restriction of Lavenant's integration-by-parts functional to a single
coordinate component of its tensor test. -/
def diskBoundaryFunctional (κ : Kernel C C) (v : Fin 2 → Phase 2 2 → C)
    (i : Fin 2) (A : Phase 2 2 → ℝ) : ℝ :=
  ∫ p, fderiv ℝ A p (Pi.single i 1, 0) +
    fderiv ℝ A p (0, v i p) ∂phaseMeasure D κ

def diskSquareBoundaryMoment (κ : Kernel C C) (v : Fin 2 → Phase 2 2 → C)
    (i j : Fin 2) (ψ : E → ℝ) : ℝ :=
  (∫ x : C, diskMoment κ j x * fderiv ℝ ψ (T x) (T (Pi.single i 1)) ∂μ) +
  (∫ x : C, diskMomentFlux κ v i j x * ψ (T x) ∂μ)

theorem disk_square_cutoff_exists (j : Fin 2) :
    ∃ f : C → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ y ∈ S, f y = (y j)^2) ∧
      (∀ y ∈ S, ∀ u : C, fderiv ℝ f y u = 2*y j*u j) := by
  obtain ⟨η,hη,hηC,hη1⟩ := compact_target_cutoff_one (show IsCompact S from isCompact_Icc)
  let f (y : C) := η y*(y j)^2
  refine ⟨f,hη.mul ((contDiff_apply ℝ ℝ j).pow 2),hηC.mul_right,?_,?_⟩
  · intro y hy
    simp only [f,(hη1 y hy).eq_of_nhds,one_mul]
  · intro y hy u
    have Q : f =ᶠ[𝓝 y] fun z ↦ (z j)^2 :=
      (hη1 y hy).mono fun z hz ↦ by simp only [f,hz,one_mul]
    rw [Q.fderiv_eq,((hasFDerivAt_apply (𝕜:=ℝ) j y).pow 2).fderiv]
    simp [smul_eq_mul]

theorem disk_boundaryFunctional_square_tensor {κ : Kernel C C} [IsMarkovKernel κ]
    {v : Fin 2 → Phase 2 2 → C} (hv : AdmissibleVelocity D κ v)
    (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0)
    (i j : Fin 2) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {f : C → ℝ} (hf : ContDiff ℝ ∞ f)
    (fS : ∀ y ∈ S, f y = (y j)^2)
    (dS : ∀ y ∈ S, ∀ u : C, fderiv ℝ f y u = 2*y j*u j) :
    diskBoundaryFunctional κ v i (fun p ↦ ψ (T p.1) * f p.2) =
      diskSquareBoundaryMoment κ v i j ψ := by
  haveI := phaseFinite D κ disk_finite_volume
  let e := T (Pi.single i 1)
  let dψ (x : C) := fderiv ℝ ψ (T x) e
  have dC : Continuous (fun x : E ↦ fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have dB := dC.bounded_above_of_compact_support (hc.fderiv_apply ℝ e)
  obtain ⟨A,hA⟩ := dB
  obtain ⟨B,hB⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hφ : ∀ᵐ p ∂phaseMeasure D κ, p.2∈S :=
    Measure.ae_compProd_of_ae_ae (isClosed_Icc.measurableSet.preimage measurable_snd)
      (cs.mono fun x hx ↦ ae_iff.mpr hx)
  have iF : Integrable (fun p : Phase 2 2 ↦ (p.2 j)^2) (phaseMeasure D κ) := by
    refine (integrable_const (1:ℝ)).mono'
      (((measurable_pi_apply j).comp measurable_snd).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hφ] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have a : (-1:ℝ) ≤ p.2 j := hp.1 j
    have b : p.2 j ≤ 1 := hp.2 j
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have iV := (disk_phase_square_flux_memLp hv cs i j).integrable (by norm_num)
  have i₁ : Integrable (fun p : Phase 2 2 ↦ (p.2 j)^2 * dψ p.1) (phaseMeasure D κ) := by
    simpa only [mul_comm] using iF.bdd_mul
      ((dC.comp (T).continuous).comp continuous_fst).aestronglyMeasurable
      ⟨A,fun p : Phase 2 2 ↦ hA (T p.1)⟩
  have i₂ : Integrable (fun p : Phase 2 2 ↦ (2*p.2 j*v i p j)*ψ (T p.1)) (phaseMeasure D κ) := by
    simpa only [mul_comm] using iV.bdd_mul
      ((hψ.continuous.comp (T).continuous).comp continuous_fst).aestronglyMeasurable
      ⟨B,fun p : Phase 2 2 ↦ hB (T p.1)⟩
  unfold diskBoundaryFunctional diskSquareBoundaryMoment
  have Q : (fun p : Phase 2 2 ↦ fderiv ℝ (fun z : Phase 2 2 ↦ ψ (T z.1) * f z.2) p (Pi.single i 1, 0) +
      fderiv ℝ (fun z : Phase 2 2 ↦ ψ (T z.1) * f z.2) p (0, v i p)) =ᵐ[phaseMeasure D κ]
      (fun p : Phase 2 2 ↦ (p.2 j)^2 * dψ p.1 + (2*p.2 j*v i p j)*ψ (T p.1)) := by
    filter_upwards [hφ] with p hp
    have H := ((hψ.differentiable (by simp) (T p.1)).hasFDerivAt.comp p
      ((T).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜:=ℝ)))).mul
      ((hf.differentiable (by simp) p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜:=ℝ)))
    change fderiv ℝ ((ψ ∘ T ∘ Prod.fst) * (f ∘ Prod.snd)) p (Pi.single i 1,0) +
      fderiv ℝ ((ψ ∘ T ∘ Prod.fst) * (f ∘ Prod.snd)) p (0,v i p) = _
    rw [H.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,Function.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Pi.zero_apply,
      map_zero,ContinuousLinearEquiv.map_zero,zero_mul,mul_zero,zero_add,add_zero,fS _ hp,dS _ hp]
    change (p.2 j)^2 * dψ p.1 + ψ (T p.1) * (2*p.2 j*v i p j) = _
    ring
  rw [integral_congr_ae Q,integral_add i₁ i₂]
  unfold phaseMeasure
  rw [Measure.integral_compProd i₁,Measure.integral_compProd i₂]
  simp only [integral_mul_const,diskMoment,diskMomentFlux,dψ,e]

#print axioms disk_moment_memLp
#print axioms disk_momentFlux_memLp
#print axioms disk_square_cutoff_exists
#print axioms disk_boundaryFunctional_square_tensor
end
end WassersteinHarmonicMapUniqueness
