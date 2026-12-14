import MathProofs.WassersteinDiskMomentFlux
import MathProofs.WassersteinDiskFluxMomentTrace

/-! Equality of the genuine finite-action boundary functional implies
cancellation of the zero-extended moment gradient, and therefore yields
the projected inward endpoint and the disk kinetic lower bound. -/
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

theorem disk_boundary_tensor_smooth_compact {ψ : E → ℝ} {f : C → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun p : Phase 2 2 ↦ ψ (T p.1)*f p.2) ∧
      HasCompactSupport (fun p : Phase 2 2 ↦ ψ (T p.1)*f p.2) := by
  let u := ψ ∘ T
  have cs : ContDiff ℝ ∞ u := hs.comp (T).contDiff
  have cc : HasCompactSupport u := hc.comp_homeomorph (T).toHomeomorph
  refine ⟨(cs.comp contDiff_fst).mul (fs.comp contDiff_snd),?_⟩
  apply (cc.isCompact.prod fc.isCompact).of_isClosed_subset isClosed_closure
  apply closure_minimal _ ((isClosed_tsupport u).prod (isClosed_tsupport f))
  intro p hp
  change u p.1 * f p.2 ≠ 0 at hp
  exact ⟨subset_closure (left_ne_zero_of_mul hp),subset_closure (right_ne_zero_of_mul hp)⟩

def DiskSameBoundaryFunctional (κ η : Kernel C C) (v w : Fin 2 → Phase 2 2 → C) : Prop :=
  ∀ (i : Fin 2) (A : Phase 2 2 → ℝ), ContDiff ℝ ∞ A → HasCompactSupport A →
    diskBoundaryFunctional κ v i A = diskBoundaryFunctional η w i A

theorem disk_squareBoundary_congr_of_same {κ η : Kernel C C}
    [IsMarkovKernel κ] [IsMarkovKernel η] {v w : Fin 2 → Phase 2 2 → C}
    (hv : AdmissibleVelocity D κ v) (hw : AdmissibleVelocity D η w)
    (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0) (ct : ∀ᵐ x ∂μ, η x Sᶜ = 0)
    (eq : DiskSameBoundaryFunctional κ η v w) (i j : Fin 2)
    {ψ : E → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    diskSquareBoundaryMoment κ v i j ψ = diskSquareBoundaryMoment η w i j ψ := by
  obtain ⟨f,fs,fc,ff,fd⟩ := disk_square_cutoff_exists j
  obtain ⟨as,ac⟩ := disk_boundary_tensor_smooth_compact hs hc fs fc
  exact (disk_boundaryFunctional_square_tensor hv cs i j hs hc fs ff fd).symm.trans
    ((eq i _ as ac).trans (disk_boundaryFunctional_square_tensor hw ct i j hs hc fs ff fd))

theorem disk_global_weak_of_basis {f : E → ℝ} {g : Fin 2 → E → ℝ}
    (mf : MemLp f 2 ℒ) (mg : ∀ i, MemLp (g i) 2 ℒ)
    (h : ∀ i, weakDirectionalDerivative ℒ Set.univ (T (Pi.single i 1)) f (g i)) :
    MemLp (fun x ↦ T (fun i ↦ g i x)) 2 ℒ ∧
      globalWeakGradient f (fun x ↦ T (fun i ↦ g i x)) := by
  refine ⟨?_,?_⟩
  · apply memLp_piLp_iff.mpr
    intro i
    exact mg i
  · intro z ψ ps pc pp
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have EI (i : Fin 2) : T (Pi.single i (1:ℝ)) = e i := by
      rw [EuclideanSpace.basisFun_apply]
      ext j
      rfl
    have H (i : Fin 2) := h i ψ ps pc pp
    simp_rw [EI] at H
    have Z : ∑ i : Fin 2, z i • e i = z := by
      simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr z
    have df (x : E) : fderiv ℝ ψ x z = ∑ i : Fin 2, z i * fderiv ℝ ψ x (e i) := by
      conv_lhs => rw [← Z]
      simp only [_root_.map_sum,map_smul,smul_eq_mul]
    have dg (x : E) : directionGrad (fun y ↦ T (fun i ↦ g i y)) z x =
        ∑ i : Fin 2, z i * g i x := by
      rw [directionGrad, real_inner_comm, PiLp.inner_apply]
      simp [diskCoordinatesToEuclidean, RCLike.inner_apply, mul_comm]
    have intf (i : Fin 2) : Integrable
        (fun x ↦ f x * fderiv ℝ ψ x (e i)) ℒ := by
      have hcont : Continuous (fun x : E ↦ fderiv ℝ ψ x (e i)) :=
        (ps.continuous_fderiv (by simp)).clm_apply continuous_const
      have nh : MemLp (fun x : E ↦ fderiv ℝ ψ x (e i)) 2 ℒ :=
        hcont.memLp_of_hasCompactSupport (pc.fderiv_apply ℝ (e i))
      exact mf.integrable_mul nh
    have intg (i : Fin 2) : Integrable (fun x ↦ g i x * ψ x) ℒ :=
      (mg i).integrable_mul (smooth_test_l2 ps pc)
    simp_rw [df,dg,Finset.mul_sum,Finset.sum_mul]
    simp_rw [show ∀ x i, f x * (z i * fderiv ℝ ψ x (e i)) =
        z i * (f x * fderiv ℝ ψ x (e i)) from fun x i ↦ by ring,
      show ∀ x i, z i * g i x * ψ x = z i * (g i x * ψ x) from fun x i ↦ by ring]
    rw [integral_finset_sum _ (fun i _ ↦ (intf i).const_mul _),
      integral_finset_sum _ (fun i _ ↦ (intg i).const_mul _)]
    simp_rw [integral_const_mul,H,mul_neg]
    simp

theorem disk_global_weak_moment_difference {κ η : Kernel C C}
    [IsMarkovKernel κ] [IsMarkovKernel η] {v w : Fin 2 → Phase 2 2 → C}
    (hv : AdmissibleVelocity D κ v) (hw : AdmissibleVelocity D η w)
    (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0) (ct : ∀ᵐ x ∂μ, η x Sᶜ = 0)
    (eq : DiskSameBoundaryFunctional κ η v w) (j : Fin 2) :
    let f := (Ω).indicator (fun x ↦ diskMoment κ j ((T).symm x) - diskMoment η j ((T).symm x))
    ∃ G : E → E, MemLp f 2 ℒ ∧ MemLp G 2 ℒ ∧ globalWeakGradient f G := by
  intro f
  let g (i : Fin 2) := (Ω).indicator (fun x ↦ diskMomentFlux κ v i j ((T).symm x) -
    diskMomentFlux η w i j ((T).symm x))
  have hm := disk_coordinate_restrict_measurePreserving
  have hm' := hm.symm (T).toHomeomorph.toMeasurableEquiv
  have mκ : MemLp (diskMoment κ j ∘ (T).symm) 2 ρ := (disk_moment_memLp κ cs j).comp_measurePreserving hm'
  have mη : MemLp (diskMoment η j ∘ (T).symm) 2 ρ := (disk_moment_memLp η ct j).comp_measurePreserving hm'
  have vκ (i : Fin 2) : MemLp (diskMomentFlux κ v i j ∘ (T).symm) 2 ρ :=
    (disk_momentFlux_memLp hv cs i j).comp_measurePreserving hm'
  have vη (i : Fin 2) : MemLp (diskMomentFlux η w i j ∘ (T).symm) 2 ρ :=
    (disk_momentFlux_memLp hw ct i j).comp_measurePreserving hm'
  have mf : MemLp f 2 ℒ := (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr (mκ.sub mη)
  have mg (i : Fin 2) : MemLp (g i) 2 ℒ := (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr ((vκ i).sub (vη i))
  have H (i : Fin 2) : weakDirectionalDerivative ℒ Set.univ (T (Pi.single i 1)) f (g i) := by
    intro ψ ps pc _
    let a := T (Pi.single i 1)
    let dψ (x : E) := fderiv ℝ ψ x a
    have l : MemLp dψ 2 ℒ :=
      ((ps.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (pc.fderiv_apply ℝ a)
    have r := smooth_test_l2 ps pc
    have L (ν : Kernel C C) : (∫ x : E, diskMoment ν j ((T).symm x) * dψ x ∂ρ) =
        ∫ x : C, diskMoment ν j x * dψ (T x) ∂μ := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (hm.integral_comp (T).toHomeomorph.measurableEmbedding
          (fun x : E ↦ diskMoment ν j ((T).symm x)*dψ x)).symm
    have R (ν : Kernel C C) (u : Fin 2 → Phase 2 2 → C) :
        (∫ x : E, diskMomentFlux ν u i j ((T).symm x) * ψ x ∂ρ) =
        ∫ x : C, diskMomentFlux ν u i j x * ψ (T x) ∂μ := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (hm.integral_comp (T).toHomeomorph.measurableEmbedding
          (fun x : E ↦ diskMomentFlux ν u i j ((T).symm x)*ψ x)).symm
    have K := disk_squareBoundary_congr_of_same hv hw cs ct eq i j ps pc
    change (∫ x : C, diskMoment κ j x * dψ (T x) ∂μ) +
      (∫ x : C, diskMomentFlux κ v i j x * ψ (T x) ∂μ) =
      (∫ x : C, diskMoment η j x * dψ (T x) ∂μ) +
      (∫ x : C, diskMomentFlux η w i j x * ψ (T x) ∂μ) at K
    rw [← L κ,← L η,← R κ v,← R η w] at K
    change (∫ x : E, f x * dψ x ∂ℒ) = -(∫ x : E, g i x * ψ x ∂ℒ)
    simp only [f,g,← indicator_mul_left,integral_indicator Metric.isOpen_ball.measurableSet,sub_mul]
    have Iκ : Integrable (fun x : E ↦ diskMoment κ j ((T).symm x)*dψ x) ρ :=
      mκ.integrable_mul (l.mono_measure Measure.restrict_le_self)
    have Iη : Integrable (fun x : E ↦ diskMoment η j ((T).symm x)*dψ x) ρ :=
      mη.integrable_mul (l.mono_measure Measure.restrict_le_self)
    have Jκ : Integrable (fun x : E ↦ diskMomentFlux κ v i j ((T).symm x)*ψ x) ρ :=
      (vκ i).integrable_mul (r.mono_measure Measure.restrict_le_self)
    have Jη : Integrable (fun x : E ↦ diskMomentFlux η w i j ((T).symm x)*ψ x) ρ :=
      (vη i).integrable_mul (r.mono_measure Measure.restrict_le_self)
    rw [integral_sub Iκ Iη,integral_sub Jκ Jη]
    linarith only [K]
  obtain ⟨mG,hG⟩ := disk_global_weak_of_basis mf mg H
  exact ⟨_,mf,mG,hG⟩

theorem diskMoment_eq_rms_sq (κ : Kernel C C) (j : Fin 2) (x : C) :
    diskMoment κ j x = (coordinateRMS (κ x) j)^2 := by
  have N : 0 ≤ ∫ y : C, (y j)^2 ∂κ x := integral_nonneg (fun y ↦ sq_nonneg (y j))
  exact (Real.sq_sqrt N).symm

theorem SingularDiskScalarPair.antipodal_supported (p : SingularDiskScalarPair) (neg : Bool)
    (x : C) : antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg) x Sᶜ = 0 := by
  have u := (p.bounded (T x)).1
  have v := (p.bounded (T x)).2
  have ub : |p.u (T x)| ≤ 1 := by simpa only [abs_of_nonneg u.1] using u.2
  have vb : |if neg then -p.v (T x) else p.v (T x)| ≤ 1 := by
    cases neg <;> simp [abs_neg,abs_of_nonneg v.1,v.2]
  have B := signedAtom_in_unitSquare ub vb
  change (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg) x) Sᶜ = 0
  rw [antipodalKernel_apply]
  exact (antipodalLaw_supported isClosed_Icc.measurableSet B.1 B.2).2

theorem SingularDiskScalarPair.antipodal_diskMoment (p : SingularDiskScalarPair)
    (neg : Bool) (j : Fin 2) (x : C) :
    diskMoment (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)) j x =
      (p.component j (T x))^2 := by
  rw [diskMoment_eq_rms_sq,antipodalKernel_apply,coordinateRMS_antipodalLaw]
  cases neg <;> fin_cases j <;> simp [SingularDiskScalarPair.coordAtom,SingularDiskScalarPair.component,
    signedAtom,abs_of_nonneg (p.bounded (T x)).1.1,abs_of_nonneg (p.bounded (T x)).2.1]

theorem SingularDiskScalarPair.secondMomentCancellation_of_sameBoundary
    (p : SingularDiskScalarPair) (neg : Bool) {κ : Kernel C C} [IsMarkovKernel κ]
    {v : Fin 2 → Phase 2 2 → C} (hv : AdmissibleVelocity D κ v)
    (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0)
    (eq : DiskSameBoundaryFunctional κ (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg))
      v (atomVelocity (p.coordAtom neg))) :
    DiskSecondMomentBoundaryCancellation p κ := by
  intro j
  have W := disk_global_weak_moment_difference hv (p.admissible_atom_velocity neg).1
    cs (Eventually.of_forall (p.antipodal_supported neg)) eq j
  simpa only [p.antipodal_diskMoment neg,ContinuousLinearEquiv.apply_symm_apply,
    diskSecondMomentDifference,diskMoment_eq_rms_sq κ] using W

theorem SingularDiskScalarPair.kinetic_ge_of_sameBoundaryFunctional
    (p : SingularDiskScalarPair) (neg : Bool) {κ : Kernel C C} [IsMarkovKernel κ]
    {v : Fin 2 → Phase 2 2 → C} (hv : AdmissibleVelocity D κ v)
    (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0)
    (eq : DiskSameBoundaryFunctional κ (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg))
      v (atomVelocity (p.coordAtom neg))) :
    dirichletEnergy D (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)) ≤ dirichletEnergy D κ := by
  have zeroS : (0 : C) ∈ S := by
    change (-1 : C) ≤ 0 ∧ (0 : C) ≤ 1
    constructor <;> intro i <;> norm_num
  obtain ⟨η,hη,e,sη⟩ := kernel_supported_representative κ isClosed_Icc.measurableSet zeroS cs
  letI := hη
  have same := phaseMeasure_congr_kernel_ae e
  have hv' : AdmissibleVelocity D η v := (admissibleVelocity_congr_phase same v).mpr hv
  have eq' : DiskSameBoundaryFunctional η
      (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)) v
      (atomVelocity (p.coordAtom neg)) := by
    intro i A as ac
    unfold diskBoundaryFunctional
    rw [same]
    exact eq i A as ac
  have F := p.secondMomentCancellation_of_sameBoundary neg hv' (Eventually.of_forall sη) eq'
  exact (p.kinetic_ge_of_secondMomentBoundaryCancellation η sη F neg).trans_eq
    (dirichletEnergy_congr_kernel_ae e)

#print axioms disk_squareBoundary_congr_of_same
#print axioms disk_global_weak_of_basis
#print axioms disk_global_weak_moment_difference
#print axioms SingularDiskScalarPair.secondMomentCancellation_of_sameBoundary
#print axioms SingularDiskScalarPair.kinetic_ge_of_sameBoundaryFunctional
end
end WassersteinHarmonicMapUniqueness
