import MathProofs.WassersteinWeakDualCoordinates
import MathProofs.WassersteinTransportDualIncrement
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Transport the manuscript's phase-law to the Euclidean source
encoding used for isotropic approximants. Target coordinates are unchanged. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {Ω : Set (Coord d)} {μ : Kernel (Coord d) (Coord q)}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Coord q
local notation "πE" => EuclideanSpace.measurableEquiv (Fin d)
local notation "πL" => EuclideanSpace.equiv (Fin d) ℝ

def euclidSourceDomain (Ω : Set (Coord d)) : Set X := πE ⁻¹' Ω

def euclidSourceKernel (μ : Kernel (Coord d) Y) : Kernel X Y :=
  μ.comap πE (πE).measurable

def euclidPhaseMap (p : X×Y) : Phase d q := (πE p.1,p.2)

theorem euclidPhaseMap_measurable : Measurable (@euclidPhaseMap d q) :=
  (πE).measurable.prodMap measurable_id

theorem euclidSourceDomain_open (hΩ : IsOpen Ω) : IsOpen (euclidSourceDomain Ω) :=
  (πL).continuous.isOpen_preimage _ hΩ

theorem euclidSource_restrict_map (hΩ : MeasurableSet Ω) :
    ((volume : Measure X).restrict (euclidSourceDomain Ω)).map πE =
      (volume : Measure (Coord d)).restrict Ω := by
  rw [euclidSourceDomain,← MeasurableEmbedding.restrict_map (πE).measurableEmbedding,
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).map_eq]

theorem euclidPhaseMap_push (hΩ : MeasurableSet Ω)
    [IsSFiniteKernel μ] [SFinite ((volume : Measure X).restrict (euclidSourceDomain Ω))]
    [SFinite ((volume : Measure (Coord d)).restrict Ω)] :
    (((volume : Measure X).restrict (euclidSourceDomain Ω)).compProd
        (euclidSourceKernel μ)).map euclidPhaseMap = phaseMeasure Ω μ := by
  let ν := (volume : Measure X).restrict (euclidSourceDomain Ω)
  let m := (volume : Measure (Coord d)).restrict Ω
  have V : ν.map πE = m := euclidSource_restrict_map hΩ
  let κ := euclidSourceKernel μ
  haveI : IsSFiniteKernel κ := inferInstanceAs (IsSFiniteKernel (μ.comap πE (πE).measurable))
  ext s hs
  rw [Measure.map_apply euclidPhaseMap_measurable hs,
    Measure.compProd_apply (euclidPhaseMap_measurable hs)]
  change _ = (m.compProd μ) s
  rw [Measure.compProd_apply hs,← V,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (πE).measurable]
  rfl

def euclidJointTest (c : WeakTest Ω q →₀ ℝ) (i : Fin d) (p : X×Y) : ℝ :=
  weakJointTest c i (euclidPhaseMap p)

def euclidJointDerivative (c : WeakTest Ω q →₀ ℝ) (i : Fin d) (p : X×Y) : X×Y →L[ℝ] ℝ :=
  (fderiv ℝ (weakJointTest c i) (euclidPhaseMap p)).comp
    ((πL : X →L[ℝ] Coord d).prodMap (ContinuousLinearMap.id ℝ Y))

theorem euclidJointTest_derivative (c : WeakTest Ω q →₀ ℝ) (i : Fin d) (p : X×Y) :
    HasFDerivAt (euclidJointTest c i) (euclidJointDerivative c i p) p :=
  ((weakJointTest_contDiff c i).differentiable (by simp) (euclidPhaseMap p)).hasFDerivAt.comp p
    ((πL : X →L[ℝ] Coord d).prodMap (ContinuousLinearMap.id ℝ Y)).hasFDerivAt

theorem euclidJointDerivative_source (c : WeakTest Ω q →₀ ℝ) (i : Fin d) (p : X×Y) :
    euclidJointDerivative c i p (EuclideanSpace.single i 1,0) =
      fderiv ℝ (weakJointTest c i) (euclidPhaseMap p) (Pi.single i 1,0) := by
  rfl

theorem euclidJointDerivative_target (c : WeakTest Ω q →₀ ℝ) (i : Fin d) (p : X×Y) (v : Y) :
    euclidJointDerivative c i p (0,v) =
      fderiv ℝ (weakJointTest c i) (euclidPhaseMap p) (0,v) := by
  change (fderiv ℝ (weakJointTest c i) (euclidPhaseMap p)) (πL 0,v) = _
  rw [map_zero]

local notation "H" => EuclideanSpace ℝ (Fin q)

def euclidJointGradient (c : WeakTest Ω q →₀ ℝ) (p : X×Y) (i : Fin d) : H :=
  dualEuclidean q (fun j ↦ euclidJointDerivative c i p (0,Pi.single j 1))

theorem euclidJointGradient_norm (c : WeakTest Ω q →₀ ℝ) (p : X×Y) (i : Fin d) :
    ‖euclidJointGradient c p i‖^2 =
      ∑ j : Fin q, (fderiv ℝ (weakJointTest c i) (euclidPhaseMap p) (0,Pi.single j 1))^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  change ‖euclidJointDerivative c i p (0,Pi.single j 1)‖^2 = _
  rw [euclidJointDerivative_target,Real.norm_eq_abs,sq_abs]

theorem euclid_joint_dual_local_eq (hΩ : MeasurableSet Ω)
    [IsSFiniteKernel μ] [SFinite ((volume : Measure X).restrict (euclidSourceDomain Ω))]
    [SFinite ((volume : Measure (Coord d)).restrict Ω)] [IsFiniteMeasure (phaseMeasure Ω μ)]
    (c : WeakTest Ω q →₀ ℝ) :
    let ρ := ((volume : Measure X).restrict (euclidSourceDomain Ω)).compProd (euclidSourceKernel μ);
    -(∫ p : X×Y, ∑ i, euclidJointDerivative c i p (EuclideanSpace.single i 1,0) ∂ρ) -
       (∫ p : X×Y, ∑ i, ‖euclidJointGradient c p i‖^2 ∂ρ)/2 =
      dualRhs (weakFieldRhs (phaseMeasure Ω μ)) c -
        ‖dualCombo (weakRieszTest (phaseMeasure Ω μ)) c‖^2/2 := by
  let ρ := ((volume : Measure X).restrict (euclidSourceDomain Ω)).compProd (euclidSourceKernel μ)
  have h : ρ.map euclidPhaseMap = phaseMeasure Ω μ := euclidPhaseMap_push hΩ
  have ms : Measurable (fun z : Phase d q ↦ ∑ i : Fin d,
      fderiv ℝ (weakJointTest c i) z (Pi.single i 1,0)) :=
    Finset.measurable_fun_sum _ (fun i _ ↦
      ((weakJointTest_contDiff c i).continuous_fderiv_apply (by simp)).measurable.comp
        (measurable_id.prodMk measurable_const))
  have mt : Measurable (fun z : Phase d q ↦ ∑ i : Fin d, ∑ j : Fin q,
      (fderiv ℝ (weakJointTest c i) z (0,Pi.single j 1))^2) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ Finset.measurable_fun_sum _ (fun j _ ↦
      (((weakJointTest_contDiff c i).continuous_fderiv_apply (by simp)).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const _))
  have S := integral_map (μ:=ρ) euclidPhaseMap_measurable.aemeasurable ms.aestronglyMeasurable
  have T := integral_map (μ:=ρ) euclidPhaseMap_measurable.aemeasurable mt.aestronglyMeasurable
  rw [h] at S T
  simp only [euclidJointDerivative_source,euclidJointGradient_norm]
  rw [← S,← T,weakJointTest_combo_rhs,weakJointTest_combo_norm_sq]

theorem euclidJointTest_continuous (c : WeakTest Ω q →₀ ℝ) (i : Fin d) :
    Continuous (euclidJointTest c i) :=
  continuous_iff_continuousAt.mpr (fun p ↦ (euclidJointTest_derivative c i p).continuousAt)

theorem euclidJointTest_support (c : WeakTest Ω q →₀ ℝ) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ euclidSourceDomain Ω ∧
      ∀ i x, x ∉ C → ∀ y, euclidJointTest c i (x,y) = 0 := by
  obtain ⟨C,cC,sub,supp⟩ := weakJointTest_support c
  let e := dualEuclidean d
  refine ⟨e '' C,cC.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change πE (e x) ∈ Ω
    simpa only [e,dualEuclidean,MeasurableEquiv.apply_symm_apply] using sub hx
  · intro i x hx y
    change weakJointTest c i (πE x,y) = 0
    apply supp i (πE x) _ y
    intro h
    exact hx ⟨πE x,h,(πE).symm_apply_apply x⟩

theorem euclidJointGradient_continuous (c : WeakTest Ω q →₀ ℝ) (i : Fin d) :
    Continuous (fun p : X×Y ↦ euclidJointGradient c p i) := by
  let F (p : X×Y) (j : Fin q) := fderiv ℝ (weakJointTest c i) (euclidPhaseMap p) (0,Pi.single j 1)
  have e : Continuous (dualEuclidean q) := (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous
  have pC : Continuous (@euclidPhaseMap d q) := (πL).continuous.prodMap continuous_id
  have hF : Continuous F := continuous_pi (fun j ↦
    ((weakJointTest_contDiff c i).continuous_fderiv_apply (by simp)).comp (pC.prodMk continuous_const))
  simpa only [Function.comp_apply,F,euclidJointGradient,euclidJointDerivative_target] using e.comp hF

theorem euclidJointTest_smooth_compact (c : WeakTest Ω q →₀ ℝ) (i : Fin d) :
    ContDiff ℝ ∞ (euclidJointTest c i) ∧ HasCompactSupport (euclidJointTest c i) := by
  let A := (πL).prodCongr (ContinuousLinearEquiv.refl ℝ Y)
  have sm := (weakJointTest_contDiff c i).comp A.contDiff
  have cp := (weakJointTest_compact c i).comp_homeomorph A.toHomeomorph
  exact ⟨sm,cp⟩

theorem euclidJointDerivative_gradient_pair (c : WeakTest Ω q →₀ ℝ)
    (i : Fin d) (p : X×Y) (v : Y) :
    euclidJointDerivative c i p (0,v) =
      ⟪euclidJointGradient c p i,dualEuclidean q v⟫_ℝ := by
  rw [euclidJointDerivative_target,apply_target_fderiv_as_coordinate_sum]
  simp only [PiLp.inner_apply,RCLike.inner_apply,euclidJointGradient,euclidJointDerivative_target]
  apply Finset.sum_congr rfl
  intro j _
  change _ = v j * (starRingEnd ℝ) (fderiv ℝ (weakJointTest c i) (euclidPhaseMap p) (0,Pi.single j 1))
  rw [starRingEnd_apply,star_trivial,mul_comm]

#print axioms euclidJointTest_smooth_compact
#print axioms euclidJointDerivative_gradient_pair
#print axioms euclidJointTest_support
#print axioms euclidJointGradient_continuous
#print axioms euclidJointGradient_norm
#print axioms euclid_joint_dual_local_eq
#print axioms euclidPhaseMap_push
#print axioms euclidJointTest_derivative
#print axioms euclidJointDerivative_source
#print axioms euclidJointDerivative_target
end
end WassersteinHarmonicMapUniqueness
