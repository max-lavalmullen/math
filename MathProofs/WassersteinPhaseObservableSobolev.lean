import MathProofs.WassersteinPhaseTensorBoundary
import MathProofs.WassersteinPhaseFiberL2

/-! Equal boundary functional forces each compactly supported C¹ target
observable's difference to have its expected zero-extended weak L² gradient. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1700000
variable {d q : ℕ} {U : Set (Coord d)}
local notation "P" => Phase d q
local notation "X" => Coord d
local notation "Y" => Coord q

theorem phase_observable_memLp {κ : Kernel X Y} [IsMarkovKernel κ] (hU : volume U < ⊤)
    {f : Y → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    MemLp (fun x ↦ ∫ y, f y ∂κ x) 2 (volume.restrict U) := by
  haveI := phaseFinite U κ hU
  obtain ⟨M,hM⟩ := hf.bounded_above_of_compact_support hfc
  have L : MemLp (fun p : P ↦ f p.2) 2 (phaseMeasure U κ) :=
    MemLp.of_bound (hf.comp continuous_snd).aestronglyMeasurable M
      (Eventually.of_forall (fun p ↦ hM p.2))
  exact integral_fiber_memLp_two (U:=U) (κ:=κ) (F:=fun p : P ↦ f p.2) L

theorem phase_observable_flux_joint_memLp {κ : Kernel X Y} [IsMarkovKernel κ] (hU : volume U < ⊤)
    {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (i : Fin d)
    {f : Y → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    MemLp (fun p : P ↦ fderiv ℝ f p.2 (v i p)) 2 (phaseMeasure U κ) := by
  haveI := phaseFinite U κ hU
  have cV := hf.continuous_fderiv le_rfl
  have v₂ : MemLp (v i) 2 (phaseMeasure U κ) :=
    memLp_pi_iff.mpr (admissible_coordinate_memLp hv i)
  obtain ⟨L,hL⟩ := cV.bounded_above_of_compact_support (hfc.fderiv ℝ)
  refine (v₂.norm.const_mul (max L 0)).mono' ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd :
        Continuous (fun z : (Y →L[ℝ] ℝ) × Y ↦ z.1 z.2)).measurable.comp_aemeasurable
          (((cV.comp continuous_snd).measurable.aemeasurable).prodMk (hv.1 i).aemeasurable)
        |>.aestronglyMeasurable
  · exact Eventually.of_forall (fun p ↦
      ((fderiv ℝ f p.2).le_opNorm (v i p)).trans
        (mul_le_mul_of_nonneg_right ((hL p.2).trans (le_max_left _ _)) (norm_nonneg _)))

theorem phase_observable_flux_memLp {κ : Kernel X Y} [IsMarkovKernel κ] (hU : volume U < ⊤)
    {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (i : Fin d)
    {f : Y → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    MemLp (fun x ↦ ∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) 2 (volume.restrict U) := by
  haveI := phaseFinite U κ hU
  exact integral_fiber_memLp_two (U:=U) (κ:=κ) (F:=fun p : P ↦ fderiv ℝ f p.2 (v i p))
    (phase_observable_flux_joint_memLp hU hv i hf hfc)

theorem phase_observable_difference_global_weakL2 {κ η : Kernel X Y}
    [IsMarkovKernel κ] [IsMarkovKernel η] {v w : Fin d → P → Y}
    (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (mU : MeasurableSet U) (hU : volume U < ⊤)
    (h : PhaseSameBoundaryFunctional U κ η v w)
    {f : Y → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    let a := U.indicator (fun x ↦ (∫ y, f y ∂κ x) - ∫ y, f y ∂η x)
    let b (i : Fin d) := U.indicator (fun x ↦
      (∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) - ∫ y, fderiv ℝ f y (w i (x,y)) ∂η x)
    MemLp a 2 volume ∧ ∀ i, MemLp (b i) 2 volume ∧
      weakDirectionalDerivative volume (univ : Set X) (Pi.single i 1) a (b i) := by
  dsimp only
  refine ⟨(memLp_indicator_iff_restrict mU).mpr
    ((phase_observable_memLp (κ:=κ) hU hf.continuous hfc).sub
      (phase_observable_memLp (κ:=η) hU hf.continuous hfc)),fun i ↦ ⟨?_,?_⟩⟩
  · exact (memLp_indicator_iff_restrict mU).mpr
      ((phase_observable_flux_memLp hU hv i hf hfc).sub
        (phase_observable_flux_memLp hU hw i hf hfc))
  · exact phase_observable_difference_global_weak hv hw mU hU h i hf hfc

#print axioms phase_observable_memLp
#print axioms phase_observable_flux_joint_memLp
#print axioms phase_observable_flux_memLp
#print axioms phase_observable_difference_global_weakL2
end
end WassersteinHarmonicMapUniqueness
