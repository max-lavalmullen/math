import MathProofs.WassersteinPhaseBoundaryC1
import MathProofs.WassersteinWeakMoment

/-! Boundary terms on separated source and target tests, without imposing
interior support on the source test. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 900000
variable {d q : ℕ} {U : Set (Coord d)}
local notation "P" => Phase d q
local notation "X" => Coord d
local notation "Y" => Coord q

theorem phase_boundaryFunctional_tensor_integrable {κ : Kernel X Y} [IsMarkovKernel κ]
    (hU : volume U < ⊤) {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (i : Fin d)
    {ψ : X → ℝ} {f : Y → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    IntegrableOn (fun x ↦ (∫ y, f y ∂κ x) * fderiv ℝ ψ x (Pi.single i 1)) U ∧
    IntegrableOn (fun x ↦ (∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) * ψ x) U ∧
    phaseBoundaryFunctional U κ v i (fun p ↦ ψ p.1 * f p.2) =
      (∫ x in U, (∫ y, f y ∂κ x) * fderiv ℝ ψ x (Pi.single i 1)) +
      ∫ x in U, (∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) * ψ x := by
  haveI := phaseFinite U κ hU
  let e : X := Pi.single i 1
  let dψ (x : X) := fderiv ℝ ψ x e
  let V (p : P) := fderiv ℝ f p.2 (v i p)
  have cV := hf.continuous_fderiv le_rfl
  have v₂ : MemLp (v i) 2 (phaseMeasure U κ) :=
    memLp_pi_iff.mpr (admissible_coordinate_memLp hv i)
  have v₁ := v₂.integrable (by norm_num)
  obtain ⟨L,hL⟩ := cV.bounded_above_of_compact_support (hfc.fderiv ℝ)
  have iV : Integrable V (phaseMeasure U κ) := by
    refine (v₁.norm.const_mul (max L 0)).mono' ?_ ?_
    · exact (continuous_fst.clm_apply continuous_snd :
        Continuous (fun z : (Y →L[ℝ] ℝ) × Y ↦ z.1 z.2)).measurable.comp_aemeasurable
          (((cV.comp continuous_snd).measurable.aemeasurable).prodMk (hv.1 i).aemeasurable)
        |>.aestronglyMeasurable
    · refine Eventually.of_forall fun p ↦ ?_
      exact ((fderiv ℝ f p.2).le_opNorm (v i p)).trans
        (mul_le_mul_of_nonneg_right ((hL p.2).trans (le_max_left _ _)) (norm_nonneg _))
  have F : Integrable (fun p : P ↦ f p.2) (phaseMeasure U κ) := by
    obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
    exact Integrable.of_bound (hf.continuous.comp continuous_snd).aestronglyMeasurable M
      (Eventually.of_forall (fun p ↦ hM p.2))
  have cD : Continuous dψ := (hψ.continuous_fderiv le_rfl).clm_apply continuous_const
  have kD : HasCompactSupport dψ := (hc.fderiv ℝ).comp_left
    (g:=fun A : X →L[ℝ] ℝ ↦ A e) (by simp)
  obtain ⟨M,hM⟩ := cD.bounded_above_of_compact_support kD
  obtain ⟨N,hN⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have IP : Integrable (fun p : P ↦ f p.2 * dψ p.1) (phaseMeasure U κ) := by
    simpa only [mul_comm] using F.bdd_mul (cD.comp continuous_fst).aestronglyMeasurable
      ⟨M,fun p : P ↦ hM p.1⟩
  have IQ : Integrable (fun p : P ↦ ψ p.1 * V p) (phaseMeasure U κ) :=
    iV.bdd_mul (hψ.continuous.comp continuous_fst).aestronglyMeasurable
      ⟨N,fun p : P ↦ hN p.1⟩
  have rP := integral_fiber_integrable IP
  have rQ := integral_fiber_integrable IQ
  change Integrable (fun x ↦ ∫ y, f y * dψ x ∂κ x) (volume.restrict U) at rP
  change Integrable (fun x ↦ ∫ y, ψ x * V (x,y) ∂κ x) (volume.restrict U) at rQ
  simp_rw [integral_mul_const] at rP
  simp_rw [integral_const_mul] at rQ
  refine ⟨rP,?_ ,?_⟩
  · simpa only [V,mul_comm (ψ _)] using rQ
  have B (p : P) :
      fderiv ℝ (fun z : P ↦ ψ z.1 * f z.2) p (e,v i p) =
        f p.2 * dψ p.1 + ψ p.1 * V p := by
    have H := (((hψ.differentiable (by simp) p.1).hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜:=ℝ))).mul (((hf.differentiable (by simp) p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜:=ℝ)))))
    change fderiv ℝ ((ψ ∘ Prod.fst) * (f ∘ Prod.snd)) p (_,_) = _
    rw [H.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    change ψ p.1 * V p + f p.2 * dψ p.1 = _
    exact add_comm _ _
  rw [phaseBoundaryFunctional]
  change (∫ p, fderiv ℝ (fun z : P ↦ ψ z.1 * f z.2) p (e,v i p) ∂phaseMeasure U κ) = _
  simp_rw [B]
  rw [integral_add IP IQ]
  unfold phaseMeasure
  rw [Measure.integral_compProd IP,Measure.integral_compProd IQ]
  simp_rw [integral_mul_const,integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ mul_comm _ _

theorem phase_observable_difference_global_weak {κ η : Kernel X Y}
    [IsMarkovKernel κ] [IsMarkovKernel η] {v w : Fin d → P → Y}
    (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (mU : MeasurableSet U) (hU : volume U < ⊤)
    (h : PhaseSameBoundaryFunctional U κ η v w) (i : Fin d)
    {f : Y → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    weakDirectionalDerivative volume (univ : Set X) (Pi.single i 1)
      (U.indicator fun x ↦ (∫ y, f y ∂κ x) - ∫ y, f y ∂η x)
      (U.indicator fun x ↦ (∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) -
        ∫ y, fderiv ℝ f y (w i (x,y)) ∂η x) := by
  intro ψ hψ hc _
  have ψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  let A (p : P) := ψ p.1 * f p.2
  have AS : ContDiff ℝ 1 A := (ψ1.comp contDiff_fst).mul (hf.comp contDiff_snd)
  have AT : tsupport A ⊆ tsupport ψ ×ˢ tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport ψ).prod (isClosed_tsupport f))
    intro p hp
    change ψ p.1 * f p.2 ≠ 0 at hp
    exact ⟨subset_closure (left_ne_zero_of_mul hp),subset_closure (right_ne_zero_of_mul hp)⟩
  have AC : HasCompactSupport A := (hc.isCompact.prod hfc.isCompact).of_isClosed_subset
    (isClosed_tsupport A) AT
  have E := phase_sameBoundaryFunctional_compact_c1 hU hv hw h i AS AC
  obtain ⟨Iκ,Jκ,Kκ⟩ := phase_boundaryFunctional_tensor_integrable hU hv i ψ1 hc hf hfc
  obtain ⟨Iη,Jη,Kη⟩ := phase_boundaryFunctional_tensor_integrable hU hw i ψ1 hc hf hfc
  change phaseBoundaryFunctional U κ v i (fun p ↦ ψ p.1 * f p.2) =
    phaseBoundaryFunctional U η w i (fun p ↦ ψ p.1 * f p.2) at E
  rw [Kκ,Kη] at E
  let dor (x : X) := fderiv ℝ ψ x (Pi.single i 1)
  let M (x : X) := (∫ y, f y ∂κ x) - ∫ y, f y ∂η x
  let Q (x : X) := (∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) -
    ∫ y, fderiv ℝ f y (w i (x,y)) ∂η x
  change (∫ x, U.indicator M x * dor x) = -(∫ x, U.indicator Q x * ψ x)
  simp only [← indicator_mul_left, integral_indicator mU]
  simp only [M,Q,dor,sub_mul]
  rw [integral_sub Iκ Iη,integral_sub Jκ Jη]
  linarith only [E]

#print axioms phase_boundaryFunctional_tensor_integrable
#print axioms phase_observable_difference_global_weak
end
end WassersteinHarmonicMapUniqueness
