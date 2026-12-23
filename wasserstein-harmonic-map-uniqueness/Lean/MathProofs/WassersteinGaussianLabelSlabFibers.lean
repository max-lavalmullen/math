import MathProofs.WassersteinGaussianLabelKineticSlope
import MathProofs.WassersteinGaussianLabelDyadicFubini

/-! From admissible common velocities to the integrable, jointly
measurable space-time factors in the label slope inequality. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def realHeatSourceKinetic {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    (v : Phase d q → Coord q) (x : Coord d) (t : ℝ) : ℝ :=
  ∑ j : Fin q, realHeatSourceCoordinateDefect κ v j x t

def sourceFiberEnergy {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    (v : Phase d q → Coord q) (x : Coord d) : ℝ :=
  ∑ j : Fin q, ∫ y,(v (x,y) j)^2 ∂κ x

theorem realHeatSourceKinetic_measurable {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    [IsMarkovKernel κ] {v : Phase d q → Coord q} (mv : Measurable v) :
    Measurable (fun p : Coord d × ℝ ↦ realHeatSourceKinetic κ v p.1 p.2) :=
  Finset.measurable_sum _ fun _ _ ↦ realHeatSourceCoordinateDefect_measurable κ mv _

theorem admissibleVelocity_fiber_sq {d q : ℕ} {Ω U : Set (Coord d)} (hUΩ : U ⊆ Ω)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v) (i : Fin d)
    (mv : Measurable (v i)) :
    Integrable (sourceFiberEnergy κ (v i)) (volume.restrict U) ∧
    (∀ᵐ x ∂volume.restrict U, ∀ j : Fin q, MemLp (fun y ↦ v i (x,y) j) 2 (κ x)) := by
  have iV (j : Fin q) : Integrable (fun p ↦ (v i p j)^2) (phaseMeasure Ω κ) :=
    (memLp_two_iff_integrable_sq (admissible_coordinate_memLp hv i j).aestronglyMeasurable).mp
      (admissible_coordinate_memLp hv i j)
  have hU : volume.restrict U ≤ volume.restrict Ω := Measure.restrict_mono hUΩ le_rfl
  refine ⟨integrable_finset_sum Finset.univ (fun j _ ↦
    (integral_fiber_integrable (Ω:=Ω) (κ:=κ) (iV j)).mono_measure hU),?_⟩
  apply ae_all_iff.mpr
  intro j
  have E := ((Measure.integrable_compProd_iff (iV j).aestronglyMeasurable).mp (iV j)).1
  have Eu : ∀ᵐ x ∂volume.restrict U, Integrable (fun y ↦ (v i (x,y) j)^2) (κ x) := ae_mono hU E
  refine Eu.mono fun x hx ↦ ?_
  have m : Measurable (fun y ↦ v i (x,y) j) :=
    (measurable_pi_apply j).comp (mv.comp (measurable_const.prodMk measurable_id))
  exact (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr hx

theorem realHeatSourceKinetic_dom {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    [IsMarkovKernel κ] {v : Phase d q → Coord q} (mv : Measurable v)
    (x : Coord d) (hv : ∀ j : Fin q, MemLp (fun y ↦ v (x,y) j) 2 (κ x))
    {t : ℝ} (ht : 0 < t) : 0 ≤ realHeatSourceKinetic κ v x t ∧
      realHeatSourceKinetic κ v x t ≤ sourceFiberEnergy κ v x := by
  have B (j : Fin q) := gaussianCoordinateDefect_nonneg_le (Real.toNNReal_pos.mpr ht).ne' (κ x)
    ((measurable_pi_apply j).comp (mv.comp (measurable_const.prodMk measurable_id))) (hv j)
  unfold realHeatSourceKinetic sourceFiberEnergy
  simp_rw [realHeatSourceCoordinateDefect_agrees κ v _ x ht]
  exact ⟨Finset.sum_nonneg fun j _ ↦ (B j).1,Finset.sum_le_sum fun j _ ↦ (B j).2⟩

theorem realHeatLabelSlab_factors {d q : ℕ} {Ω U : Set (Coord d)} (hUΩ : U ⊆ Ω)
    (hUf : volume U ≠ ⊤)
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    [IsFiniteMeasure (phaseMeasure Ω μ)] [IsFiniteMeasure (phaseMeasure Ω (equalKernel μ ν))]
    {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω μ v) (hm : AdmissibleVelocity Ω (equalKernel μ ν) v)
    {R : ℝ} (hM : ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂equalMixture (μ x) (ν x), heatNormSq y ≤ R)
    (i : Fin d) (mv : Measurable (v i)) {a b : ℝ} (ha : 0 < a) :
    let V := (volume : Measure (Coord d)).restrict U
    let W := (volume : Measure ℝ).restrict (Ioc a b)
    let D (p : Coord d × ℝ) := realHeatLabelDissipationQuotient μ ν p.1 p.2
    let K (p : Coord d × ℝ) := realHeatSourceKinetic (equalKernel μ ν) (v i) p.1 p.2
    let g (p : Coord d × ℝ) := realHeatSourceLabelPairing μ ν (v i) p.1 p.2
    Integrable D (V.prod W) ∧ Integrable K (V.prod W) ∧
      (∀ᵐ p ∂(V.prod W), 0 ≤ D p ∧ 0 ≤ K p ∧ (g p)^2 ≤ D p*K p) := by
  intro V W D K g
  haveI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact hUf.lt_top⟩
  haveI : IsFiniteMeasure W := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨iE,GK⟩ := admissibleVelocity_fiber_sq hUΩ hm i mv
  obtain ⟨_,Gμ⟩ := admissibleVelocity_fiber_sq hUΩ hv i mv
  have E : Integrable (fun p : Coord d × ℝ ↦ sourceFiberEnergy (equalKernel μ ν) (v i) p.1)
      (V.prod W) := by
    simpa only [mul_one] using iE.mul_prod (integrable_const (μ:=W) (1:ℝ))
  have fs : QuasiMeasurePreserving (Prod.fst : Coord d × ℝ → Coord d) (V.prod W) V :=
    quasiMeasurePreserving_fst
  have sn : QuasiMeasurePreserving (Prod.snd : Coord d × ℝ → ℝ) (V.prod W) W :=
    quasiMeasurePreserving_snd
  have tw := sn.ae (ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc a b)))
  have db : ∀ᵐ p ∂V.prod W, 0 ≤ D p ∧ D p ≤ (q:ℝ)*(Real.sqrt R/a)^2 := by
    filter_upwards [fs.ae hM,tw] with p hp ht
    have tpos : 0 < p.2 := ha.trans ht.1
    rw [show D p = _ from realHeatLabelDissipationQuotient_agrees μ ν p.1 tpos]
    exact realHeatLabelDissipation_bound (μ p.1) (ν p.1) hp ha ht.1.le
  have kb : ∀ᵐ p ∂V.prod W, 0 ≤ K p ∧
      K p ≤ sourceFiberEnergy (equalKernel μ ν) (v i) p.1 := by
    filter_upwards [fs.ae GK,tw] with p hp ht
    exact realHeatSourceKinetic_dom (equalKernel μ ν) mv p.1 hp (ha.trans ht.1)
  refine ⟨(integrable_const _).mono' (realHeatLabelDissipationQuotient_measurable μ ν).aestronglyMeasurable
      (db.mono fun p h ↦ by rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2),
    E.mono' (realHeatSourceKinetic_measurable (equalKernel μ ν) mv).aestronglyMeasurable
      (kb.mono fun p h ↦ by rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2),?_⟩
  filter_upwards [fs.ae hM,fs.ae GK,fs.ae Gμ,tw,db,kb] with p hp pk pm ht dp kp
  refine ⟨dp.1,kp.1,?_⟩
  have tpos : 0 < p.2 := ha.trans ht.1
  rw [show D p = _ from realHeatLabelDissipationQuotient_agrees μ ν p.1 tpos]
  apply realHeatSourceLabelPairing_sq_le μ ν v i p.1 tpos mv
    (fun j ↦ (pm j).integrable (by norm_num)) _ hp
  simpa only [equalKernel_apply] using pk

#print axioms admissibleVelocity_fiber_sq
#print axioms realHeatLabelSlab_factors
end
end WassersteinHarmonicMapUniqueness
