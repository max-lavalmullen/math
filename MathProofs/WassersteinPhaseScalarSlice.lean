import MathProofs.WassersteinVariablePhysicalSobolev
import MathProofs.WassersteinWeakMoment
import MathProofs.WassersteinZeroTraceChart

/-! The actual finite-action continuity equation yields an absolutely
continuous scalar representative on almost every inward line, with
the original flux. No boundary condition or competitor is used. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory ContinuousLinearMap
open scoped ENNReal ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem finite_action_observable_local_weak {U : Set X} (mU : MeasurableSet U)
    (hU : volume U < ⊤) {κ : Kernel X Y} [IsMarkovKernel κ]
    {v : Fin (d+1) → P → Y} (hv : AdmissibleVelocity U κ v)
    (i : Fin (d+1)) {f : Y → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) :
    weakDirectionalDerivative volume U (Pi.single i 1)
      (fun x ↦ ∫ y, f y ∂κ x) (fun x ↦ ∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) := by
  haveI := phaseFinite U κ hU
  obtain ⟨M,hM⟩ := fs.continuous.bounded_above_of_compact_support fc
  have F : MemLp (fun p : P ↦ f p.2) 2 (phaseMeasure U κ) :=
    MemLp.of_bound (fs.continuous.comp continuous_snd).aestronglyMeasurable M
      (Eventually.of_forall fun p ↦ hM p.2)
  have f1 : ContDiff ℝ 1 f := fs.of_le (by simp)
  have cV := f1.continuous_fderiv le_rfl
  have v₂ : MemLp (v i) 2 (phaseMeasure U κ) :=
    memLp_pi_iff.mpr (admissible_coordinate_memLp hv i)
  obtain ⟨L,hL⟩ := cV.bounded_above_of_compact_support (fc.fderiv ℝ)
  have V : MemLp (fun p : P ↦ fderiv ℝ f p.2 (v i p)) 2 (phaseMeasure U κ) := by
    refine (v₂.norm.const_mul (max L 0)).mono' ?_ ?_
    · exact (continuous_fst.clm_apply continuous_snd :
        Continuous (fun z : (Y →L[ℝ] ℝ) × Y ↦ z.1 z.2)).measurable.comp_aemeasurable
          (((cV.comp continuous_snd).measurable.aemeasurable).prodMk (hv.1 i).aemeasurable)
        |>.aestronglyMeasurable
    · refine Eventually.of_forall fun p ↦ ?_
      exact ((fderiv ℝ f p.2).le_opNorm (v i p)).trans
        (mul_le_mul_of_nonneg_right ((hL p.2).trans (le_max_left _ _)) (norm_nonneg _))
  exact weak_moment_of_phase mU hv i fs fc (F.integrable (by norm_num)) (V.integrable (by norm_num))

theorem physical_local_scalar_inward_primitive {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ}
    (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω) :
    ∃ b : Lp ℝ 2 (μ.restrict B), ∀ᵐ x ∂μ.restrict B,
      let Jrep (t : ℝ) := b x + ∫ u in 0..t, directionGrad G e (A (x,u+g x))
      ContinuousOn Jrep (Icc 0 s) ∧ Jrep 0 = b x ∧
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), f (A (x,t+g x)) = Jrep t := by
  let H := fun z : Z × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  obtain ⟨a,af,ag⟩ := bounded_lipschitz_global_weak_extension oΩ bΩ ch mf mg weak
  obtain ⟨b,R,_⟩ := ambient_graph_chart_trace a hA line hg hB
  have pull {Q : E → Prop} (p : ∀ᵐ y ∂(ℒ).restrict Ω, Q y) :
      ∀ᵐ x ∂μ.restrict B, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), Q (H (x,t)) := by
    have W : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 s), Q (H z) := by
      apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
      filter_upwards [hH.quasiMeasurePreserving.ae ((ae_restrict_iff' oΩ.measurableSet).1 p)]
        with z hz hz'
      exact hz (inside z.1 hz'.1 z.2 hz'.2)
    rw [← Measure.prod_restrict] at W
    exact ae_ae_of_ae_prod W
  have j : Ioc (0:ℝ) s ⊆ Ici 0 := fun _ h ↦ h.1.le
  have k : Icc (0:ℝ) s ⊆ Ici 0 := fun _ h ↦ h.1
  refine ⟨b,?_⟩
  filter_upwards [R,pull af,pull ag] with x hx hf hg'
  let Jrep (t : ℝ) := b x + ∫ u in 0..t, directionGrad G e (H (x,u))
  let Q (t : ℝ) := b x + ∫ u in 0..t, inner ℝ (a.val.2 (H (x,u))) e
  have eq (t : ℝ) (ht : t ∈ Icc 0 s) : Jrep t = Q t := by
    dsimp [Jrep,Q]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    have sub : Ioc (0:ℝ) t ⊆ Ioc 0 s := fun _ hu ↦ ⟨hu.1,hu.2.trans ht.2⟩
    have hG : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 t),
        a.val.2 (H (x,u)) = G (H (x,u)) := ae_mono (Measure.restrict_mono_set _ sub) hg'
    exact hG.mono (fun _ h ↦ congrArg (fun y : E ↦ inner ℝ y e) h.symm)
  change ContinuousOn Jrep (Icc 0 s) ∧ Jrep 0 = b x ∧
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), f (H (x,t)) = Jrep t
  refine ⟨(hx.1.mono k).congr eq,by simp [Jrep],?_⟩
  filter_upwards [hf,ae_mono (Measure.restrict_mono_set _ j) hx.2.2,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 s))] with t hr hq ht
  exact hr.symm.trans (hq.trans (eq t ⟨ht.1.le,ht.2⟩).symm)

theorem finite_action_smooth_observable_physical_weakL2 {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    {f : Y → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) :
    let U := T ⁻¹' Ω
    let F := U.indicator (fun x ↦ ∫ y, f y ∂κ x)
    let N (i : Fin (d+1)) := U.indicator (fun x ↦ ∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x)
    let G (x : E) := T (fun i ↦ N i ((T).symm x))
    MemLp (F ∘ (T).symm) 2 ℒ ∧ MemLp G 2 ℒ ∧
      ∀ z : E, weakDirectionalDerivative ℒ Ω z (F ∘ (T).symm) (directionGrad G z) := by
  let U := T ⁻¹' Ω
  let F := U.indicator (fun x ↦ ∫ y, f y ∂κ x)
  let N (i : Fin (d+1)) := U.indicator (fun x ↦ ∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x)
  have mu : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  have bu : Bornology.IsBounded U := by
    have eq : U = (T).symm '' Ω := by
      ext x
      constructor
      · intro hx
        exact ⟨T x,hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T ((T).symm y) ∈ Ω
        simpa only [(T).apply_symm_apply] using hy
    rw [eq]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  have hU : volume U < ⊤ := bu.measure_lt_top
  have f1 : ContDiff ℝ 1 f := fs.of_le (by simp)
  have mp := (phase_coordinate_measurePreserving (d:=d+1)).symm (T).toHomeomorph.toMeasurableEquiv
  have mf : MemLp (F ∘ (T).symm) 2 ℒ := ((memLp_indicator_iff_restrict mu).mpr
    (phase_observable_memLp (κ:=κ) hU fs.continuous fc)).comp_measurePreserving mp
  have mn (i : Fin (d+1)) : MemLp (N i ∘ (T).symm) 2 ℒ :=
    ((memLp_indicator_iff_restrict mu).mpr (phase_observable_flux_memLp hU hv i f1 fc)).comp_measurePreserving mp
  obtain ⟨mg,weak⟩ := phase_local_weak_of_basis mf mn (fun i ↦
    weakDirectionalDerivative_coordinate_to_physical_local i
      (weakDirectionalDerivative_indicator_source (finite_action_observable_local_weak mu hU hv i fs fc)))
  exact ⟨mf,mg,weak⟩

theorem finite_action_smooth_observable_inward_primitive {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω)
    {f : Y → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) :
    let U := T ⁻¹' Ω
    let N (i : Fin (d+1)) := U.indicator (fun x ↦ ∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x)
    let G (x : E) := T (fun i ↦ N i ((T).symm x))
    ∃ b : Lp ℝ 2 (μ.restrict B), ∀ᵐ x ∂μ.restrict B,
      let Jrep (t : ℝ) := b x + ∫ u in 0..t, directionGrad G e (A (x,u+g x))
      ContinuousOn Jrep (Icc 0 s) ∧ Jrep 0 = b x ∧
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
          (∫ y, f y ∂κ ((T).symm (A (x,t+g x)))) = Jrep t := by
  let U := T ⁻¹' Ω
  let F := U.indicator (fun x ↦ ∫ y, f y ∂κ x)
  obtain ⟨mf,mg,weak⟩ := finite_action_smooth_observable_physical_weakL2 oΩ bΩ hv fs fc
  obtain ⟨b,hb⟩ := physical_local_scalar_inward_primitive oΩ bΩ ch mf mg weak hA line hg hB inside
  refine ⟨b,?_⟩
  filter_upwards [hb,ae_restrict_mem (μ:=μ) hB] with x h hx
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2,ae_restrict_mem (μ:=volume)
    (measurableSet_Ioc : MeasurableSet (Ioc 0 s))] with t ht ti
  have hU' : (T).symm (A (x,t+g x)) ∈ U := by
    change T ((T).symm (A (x,t+g x))) ∈ Ω
    simpa only [(T).apply_symm_apply] using inside x hx t ti
  change U.indicator (fun x ↦ ∫ y, f y ∂κ x) ((T).symm (A (x,t+g x))) = _ at ht
  rwa [indicator_of_mem hU'] at ht

#print axioms finite_action_observable_local_weak
#print axioms physical_local_scalar_inward_primitive
#print axioms finite_action_smooth_observable_physical_weakL2
#print axioms finite_action_smooth_observable_inward_primitive
end
end WassersteinHarmonicMapUniqueness
