import MathProofs.WassersteinDiskBoundaryCancellation
import MathProofs.WassersteinDiskSliceCancellation
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Equality of both antipodal maps' actual boundary functionals. An arbitrary
smooth compact test is pulled back to the two graphs; the difference is
continuous down to the circle and vanishes there because the laws agree. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1100000
local notation "E" => SourceEuclidean 2
local notation "C" => Coord 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)
local notation "K" => (T ⁻¹' Metric.closedBall (0:E) 1)
local notation "μ" => (Measure.restrict (volume : Measure C) D)
local notation "P" => Phase 2 2
local notation "S" => unitTargetSquare

theorem disk_phase_boundary_test_integrable {κ : Kernel C C} [IsMarkovKernel κ]
    {v : Fin 2 → P → C} (hv : AdmissibleVelocity D κ v) (i : Fin 2)
    {A : P → ℝ} (as : ContDiff ℝ ∞ A) (ac : HasCompactSupport A) :
    Integrable (fun p ↦ fderiv ℝ A p (Pi.single i 1,v i p)) (phaseMeasure D κ) := by
  haveI := phaseFinite D κ disk_finite_volume
  have ml : MemLp (v i) 2 (phaseMeasure D κ) :=
    memLp_pi_iff.mpr (admissible_coordinate_memLp hv i)
  have ml' := ml.integrable (by norm_num)
  let e : C := Pi.single i 1
  have cd : Continuous (fderiv ℝ A) := as.continuous_fderiv (by simp)
  obtain ⟨B,b⟩ := cd.bounded_above_of_compact_support (ac.fderiv ℝ)
  let R := max B 0
  refine ((integrable_const (R * ‖e‖)).add (ml'.norm.const_mul R)).mono' ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd :
      Continuous (fun z : (P →L[ℝ] ℝ) × P ↦ z.1 z.2)).measurable.comp_aemeasurable
        (cd.measurable.aemeasurable.prodMk (aemeasurable_const.prodMk (hv.1 i).aemeasurable))
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun p ↦ ?_
    have H := (fderiv ℝ A p).le_opNorm (e,v i p)
    have B' : ‖fderiv ℝ A p‖ ≤ R := (b p).trans (le_max_left _ _)
    have hR : 0 ≤ R := le_max_right _ _
    have L : ‖(e,v i p)‖ ≤ ‖e‖ + ‖v i p‖ := by rw [Prod.norm_def]; exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    exact (H.trans ((mul_le_mul_of_nonneg_right B' (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left L hR))).trans_eq (mul_add R _ _)

def diskAntipodalTestPull (a : C → C) (A : P → ℝ) (x : C) : ℝ :=
  (A (x,a x)+A (x,-a x))/2

def diskAntipodalDerivativePull (a : C → C) (A : P → ℝ) (i : Fin 2) (x : C) : ℝ :=
  (fderiv ℝ A (x,a x) (Pi.single i 1,fderiv ℝ a x (Pi.single i 1)) +
    fderiv ℝ A (x,-a x) (Pi.single i 1,-fderiv ℝ a x (Pi.single i 1)))/2

theorem diskAntipodalTestPull_derivative {a : C → C} {A : P → ℝ} {x : C}
    (ha : DifferentiableAt ℝ a x) (hA : Differentiable ℝ A) :
    ∃ B : C →L[ℝ] ℝ, HasFDerivAt (diskAntipodalTestPull a A) B x ∧
      ∀ i, B (Pi.single i 1) = diskAntipodalDerivativePull a A i x := by
  have ap := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk ha.hasFDerivAt
  have an := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk ha.hasFDerivAt.neg
  have ap' := (hA (x,a x)).hasFDerivAt.comp x ap
  have an' := (hA (x,-a x)).hasFDerivAt.comp x an
  have V := (ap'.add an').mul_const (2⁻¹ : ℝ)
  refine ⟨_, by simpa only [diskAntipodalTestPull,div_eq_mul_inv] using V, fun i ↦ ?_⟩
  simp [diskAntipodalDerivativePull, smul_eq_mul,div_eq_inv_mul] <;> ring

theorem diskAntipodalBoundary_pullback {a : C → C} (ma : Measurable a)
    (sep : ∀ x ∈ D, a x ≠ -a x)
    (hv : AdmissibleVelocity D (antipodalKernel a ma) (atomVelocity a))
    (i : Fin 2) {A : P → ℝ} (as : ContDiff ℝ ∞ A) (ac : HasCompactSupport A) :
    Integrable (diskAntipodalDerivativePull a A i) μ ∧
      diskBoundaryFunctional (antipodalKernel a ma) (atomVelocity a) i A =
        ∫ x in D, diskAntipodalDerivativePull a A i x := by
  let F (p : P) := fderiv ℝ A p (Pi.single i 1,atomVelocity a i p)
  have I := disk_phase_boundary_test_integrable hv i as ac
  change Integrable F (phaseMeasure D (antipodalKernel a ma)) at I
  have mf : Measurable F := by
    let EV (z : (P →L[ℝ] ℝ) × P) := z.1 z.2
    have ce : Continuous EV := continuous_fst.clm_apply continuous_snd
    change Measurable (EV ∘ fun p : P ↦ (fderiv ℝ A p,(Pi.single i 1,atomVelocity a i p)))
    exact ce.measurable.comp <| (as.continuous_fderiv (by simp)).measurable.prodMk
      (measurable_const.prodMk (atomVelocity_measurable_of_measurable ma i))
  have J := integral_fiber_integrable I
  have H : (fun x ↦ ∫ y, F (x,y) ∂antipodalKernel a ma x)
      =ᵐ[μ] diskAntipodalDerivativePull a A i := by
    have mD : ∀ᵐ x ∂μ, x ∈ D := ae_restrict_mem ((Metric.isOpen_ball.preimage (T).continuous).measurableSet)
    filter_upwards [mD] with x hx
    have MF : Measurable (fun y : C ↦ F (x,y)) := mf.comp (measurable_const.prodMk measurable_id)
    rw [antipodalKernel_apply,antipodalLaw_integral (a x) MF]
    unfold F diskAntipodalDerivativePull
    rw [atomVelocity_pos,atomVelocity_neg _ _ _ (sep x hx)]
  refine ⟨J.congr H,?_⟩
  unfold diskBoundaryFunctional
  simp only [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  change (∫ p,F p ∂phaseMeasure D (antipodalKernel a ma)) = _
  unfold phaseMeasure
  rw [Measure.integral_compProd I,integral_congr_ae H]

theorem SingularDiskScalarPair.coordAtom_continuousOn (p : SingularDiskScalarPair) (neg : Bool) :
    ContinuousOn (p.coordAtom neg) K := by
  have cu : ContinuousOn (fun x : C ↦ p.u (T x)) K := p.cu.comp (T).continuous.continuousOn (fun _ h ↦ h)
  have cv : ContinuousOn (fun x : C ↦ p.v (T x)) K := p.cv.comp (T).continuous.continuousOn (fun _ h ↦ h)
  apply continuousOn_pi.mpr
  intro i
  cases neg <;> fin_cases i <;> simp [SingularDiskScalarPair.coordAtom,signedAtom,cu,cv,cv.neg]

theorem SingularDiskScalarPair.shared_boundaryFunctional (p : SingularDiskScalarPair) :
    DiskSameBoundaryFunctional
      (antipodalKernel (p.coordAtom false) (p.coordAtom_measurable false))
      (antipodalKernel (p.coordAtom true) (p.coordAtom_measurable true))
      (atomVelocity (p.coordAtom false)) (atomVelocity (p.coordAtom true)) := by
  intro i A as ac
  let a (n : Bool) := p.coordAtom n
  have sep (n : Bool) (x : C) (hx : x ∈ D) : a n x ≠ -a n x := by
    intro e
    have h := congrFun e (0:Fin 2)
    change p.u (T x) = -p.u (T x) at h
    linarith only [h,(p.positive (T x) hx).1]
  obtain ⟨I₀,B₀⟩ := diskAntipodalBoundary_pullback (p.coordAtom_measurable false)
    (sep false) (p.admissible_atom_velocity false).1 i as ac
  obtain ⟨I₁,B₁⟩ := diskAntipodalBoundary_pullback (p.coordAtom_measurable true)
    (sep true) (p.admissible_atom_velocity true).1 i as ac
  rw [B₀,B₁]
  let f := diskAntipodalTestPull (a false) A - diskAntipodalTestPull (a true) A
  let g := diskAntipodalDerivativePull (a false) A i - diskAntipodalDerivativePull (a true) A i
  suffices J : (∫ x in D, g x) = 0 by
    change (∫ x in D, diskAntipodalDerivativePull (a false) A i x -
        diskAntipodalDerivativePull (a true) A i x) = 0 at J
    rw [integral_sub I₀ I₁,sub_eq_zero] at J
    exact J
  have cont (n : Bool) : ContinuousOn (diskAntipodalTestPull (a n) A) K := by
    have ca := p.coordAtom_continuousOn n
    have cP := as.continuous.comp_continuousOn (continuous_id.continuousOn.prodMk ca)
    have cN := as.continuous.comp_continuousOn (continuous_id.continuousOn.prodMk ca.neg)
    exact (cP.add cN).div_const 2
  refine disk_integral_directional_eq_zero i ((cont false).sub (cont true)) ?_ ?_ (I₀.sub I₁)
  · intro x hx
    change ‖T x‖ = 1 at hx
    have hb : T x ∈ frontier Ω := by
      rw [frontier_ball _ (by norm_num),Metric.mem_sphere,dist_zero_right,hx]
    have e := congrArg (fun η : Measure C ↦ ∫ y,A (x,y) ∂η) (p.shared_boundary hb)
    have MA : Measurable (fun y ↦ A (x,y)) :=
      as.continuous.measurable.comp (measurable_const.prodMk measurable_id)
    change (∫ y,A (x,y) ∂antipodalLaw (a false x)) =
      ∫ y,A (x,y) ∂antipodalLaw (a true x) at e
    rw [antipodalLaw_integral _ MA,antipodalLaw_integral _ MA] at e
    exact sub_eq_zero.mpr e
  · intro x hx
    have diff (n : Bool) : DifferentiableAt ℝ (a n) x :=
      ((p.coordAtom_local_smooth n).differentiableOn (by simp) x hx).differentiableAt
        ((Metric.isOpen_ball.preimage (T).continuous).mem_nhds hx)
    obtain ⟨B,dB,b⟩ := diskAntipodalTestPull_derivative (diff false) (as.differentiable (by simp))
    obtain ⟨G,dG,e⟩ := diskAntipodalTestPull_derivative (diff true) (as.differentiable (by simp))
    exact ⟨B-G,dB.sub dG,by simp only [ContinuousLinearMap.sub_apply,b,e,g,Pi.sub_apply]⟩

theorem SingularDiskScalarPair.both_kinetic_minimize_same_boundary (p : SingularDiskScalarPair)
    {κ : Kernel C C} [IsMarkovKernel κ] {v : Fin 2 → P → C}
    (hv : AdmissibleVelocity D κ v) (cs : ∀ᵐ x ∂μ, κ x Sᶜ = 0)
    (eq : DiskSameBoundaryFunctional κ (antipodalKernel (p.coordAtom false) (p.coordAtom_measurable false))
      v (atomVelocity (p.coordAtom false))) (n : Bool) :
    dirichletEnergy D (antipodalKernel (p.coordAtom n) (p.coordAtom_measurable n)) ≤ dirichletEnergy D κ := by
  cases n
  · exact p.kinetic_ge_of_sameBoundaryFunctional false hv cs eq
  · exact p.kinetic_ge_of_sameBoundaryFunctional true hv cs
      (fun i A a b ↦ (eq i A a b).trans (p.shared_boundaryFunctional i A a b))

#print axioms disk_phase_boundary_test_integrable
#print axioms diskAntipodalTestPull_derivative
#print axioms diskAntipodalBoundary_pullback
#print axioms SingularDiskScalarPair.shared_boundaryFunctional
#print axioms SingularDiskScalarPair.both_kinetic_minimize_same_boundary
end
end WassersteinHarmonicMapUniqueness
