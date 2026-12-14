import MathProofs.WassersteinHarmonicKernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The interior radial mean property holds as equality of boundary
measures, not only when they are integrated against smooth data. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 400000
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem normalizedRadialDensity_nonneg {r : ℝ} (hr : 0 < r) (c y : E) :
    0 ≤ normalizedRadialDensity (d := d) c r y := by
  exact mul_nonneg (inv_nonneg.mpr (radialKernelMass_pos d).le)
    (mul_nonneg (zpow_nonneg hr.le _) (harmonicRadialKernel_nonneg _))

theorem normalizedRadialDensity_continuous (c : E) (r : ℝ) :
    Continuous (normalizedRadialDensity (d := d) c r) := by
  unfold normalizedRadialDensity radialKernelScale
  exact continuous_const.mul (continuous_const.mul
    (harmonicRadialKernel_smooth.continuous.comp
      ((continuous_id.sub continuous_const).const_smul _)))

def sourceRadialProbability {Ω : Set E} (c : Ω) (r : ℝ) : Measure Ω :=
  ((ℒ).comap (Subtype.val : Ω → E)).withDensity
    (fun (y : Ω) ↦ ENNReal.ofReal (normalizedRadialDensity (d := d) (c:E) r (y:E)))

theorem sourceRadialProbability_integral {Ω : Set E} (oΩ : IsOpen Ω)
    (c : Ω) {r : ℝ} (hr : 0 < r) (F : E → ℝ) :
    (∫ y : Ω, F y ∂sourceRadialProbability c r) =
      ∫ y in Ω, normalizedRadialDensity (d := d) c r y * F y := by
  let μ : Measure Ω := (ℒ).comap Subtype.val
  let g (y : Ω) : ℝ≥0∞ := ENNReal.ofReal (normalizedRadialDensity (d := d) (c:E) r (y:E))
  have gm : Measurable g :=
    ((normalizedRadialDensity_continuous (d := d) (c:E) r).measurable.comp measurable_subtype_coe).ennreal_ofReal
  have gt : ∀ᵐ y ∂μ, g y < ⊤ := ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  change (∫ y : Ω, F y ∂μ.withDensity g) = _
  rw [integral_withDensity_eq_integral_toReal_smul gm gt]
  have g_eq (y : Ω) : (g y).toReal = normalizedRadialDensity (d := d) (c:E) r (y:E) :=
    ENNReal.toReal_ofReal (normalizedRadialDensity_nonneg (d := d) hr (c:E) (y:E))
  simp only [g_eq, smul_eq_mul]
  exact integral_subtype_comap (μ := ℒ) oΩ.measurableSet
    (fun y : E ↦ normalizedRadialDensity (d := d) (c:E) r y * F y)

theorem sourceRadialProbability_isProbabilityMeasure {Ω : Set E} (oΩ : IsOpen Ω)
    (c : Ω) {r : ℝ} (hr : 0 < r) (sub : Metric.closedBall (c:E) r ⊆ Ω) :
    IsProbabilityMeasure (sourceRadialProbability c r) := by
  have z : ∀ᵐ y ∂ℒ, y ∉ Ω → normalizedRadialDensity (d := d) (c:E) r y = 0 := by
    refine ae_of_all _ (fun y hy ↦ ?_)
    by_contra H
    exact hy (sub (normalizedRadialDensity_support (d := d) hr (c:E) H))
  have full : (∫ y in Ω, normalizedRadialDensity (d := d) (c:E) r y) = 1 :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero z).trans (normalizedRadialDensity_mass (d := d) hr c)
  have mass : (sourceRadialProbability c r univ).toReal = 1 := calc
    _ = ∫ y : Ω, (1 : ℝ) ∂sourceRadialProbability c r := by simp [measureReal_def]
    _ = ∫ y in Ω, normalizedRadialDensity (d := d) (c:E) r y := by
      simpa only [mul_one] using sourceRadialProbability_integral oΩ c hr (fun _ ↦ 1)
    _ = 1 := full
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp mass⟩

theorem SmoothDirichletTrace.radial_representation {Ω : Set E} (oΩ : IsOpen Ω)
    {f : C(frontier Ω,ℝ)} {v : E → ℝ} (V : SmoothDirichletTrace Ω f v) (c : Ω)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (sub : Metric.closedBall (c:E) R ⊆ Ω) :
    v c = ∫ y : Ω, v y ∂sourceRadialProbability c r := by
  obtain ⟨g,gs,gc,a,_,ah,vh,ve⟩ := V
  obtain ⟨u,uh,ue,ur⟩ := ambient_harmonic_correction_classical oΩ ah
  have eq := harmonic_rep_unique oΩ vh uh (ve.trans ue.symm)
  rw [eq c.property, ur c c.property r R hr hR sub, sourceRadialProbability_integral oΩ c hr]
  unfold normalizedRadialAverage
  have sub' : Metric.closedBall (c:E) r ⊆ Ω :=
    (Metric.closedBall_subset_closedBall hR.le).trans sub
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ω) (f := fun y ↦
    normalizedRadialDensity (d := d) c r y * (ambientCorrectedLift (smoothAmbientGraph gs gc) a).val.1 y)]
  · apply integral_congr_ae
    filter_upwards [ve] with y hy using congrArg (fun z ↦ normalizedRadialDensity (d := d) c r y * z) hy.symm
  · refine ae_of_all _ (fun y hy ↦ ?_)
    have z : normalizedRadialDensity (d := d) (c:E) r y = 0 := by
      by_contra H
      exact hy (sub' (normalizedRadialDensity_support (d := d) hr (c:E) H))
    rw [z,zero_mul]

theorem source_boundary_harmonic_radial_kernel_eq {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B) (hd : 0 < d)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
        (∫ z, f z ∂κ x) = v x)
    (c : Ω) {r R : ℝ} (hr : 0 < r) (hR : r < R) (sub : Metric.closedBall (c:E) R ⊆ Ω) :
    (κ ∘ₖ Kernel.const Unit (sourceRadialProbability c r)) () = κ c := by
  letI := sourceRadialProbability_isProbabilityMeasure oΩ c hr
    ((Metric.closedBall_subset_closedBall hR.le).trans sub)
  let η := κ ∘ₖ Kernel.const Unit (sourceRadialProbability c r)
  let μ : ProbabilityMeasure (frontier Ω) := ⟨η (),inferInstance⟩
  let ν : ProbabilityMeasure (frontier Ω) := ⟨κ c,inferInstance⟩
  have K : IsCompact (frontier Ω) := (isCompact_closedBall (0 : E) B).of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans (closure_minimal oSub Metric.isClosed_closedBall))
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp K
  have H : μ = ν := by
    apply source_boundary_harmonic_probability_unique oΩ hB oSub hd c μ ν _ (rep c)
    intro f v V
    change (∫ z, f z ∂η ()) = v c
    rw [Kernel.integral_comp (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), Kernel.const_apply]
    exact (integral_congr_ae (ae_of_all _ (fun x ↦ rep x f v V))).trans
      (V.radial_representation oΩ c hr hR sub).symm
  exact congrArg Subtype.val H

theorem source_boundary_harmonic_borel_radial {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B) (hd : 0 < d)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
        (∫ z, f z ∂κ x) = v x)
    {f : frontier Ω → ℝ} (fm : Measurable f) {M : ℝ} (fb : ∀ z, ‖f z‖ ≤ M)
    (c : Ω) {r R : ℝ} (hr : 0 < r) (hR : r < R) (sub : Metric.closedBall (c:E) R ⊆ Ω) :
    (∫ z, f z ∂κ c) = ∫ y : Ω, (∫ z, f z ∂κ y) ∂sourceRadialProbability c r := by
  rw [← source_boundary_harmonic_radial_kernel_eq oΩ hB oSub hd κ rep c hr hR sub]
  haveI := sourceRadialProbability_isProbabilityMeasure oΩ c hr
    ((Metric.closedBall_subset_closedBall hR.le).trans sub)
  have hi : Integrable f ((κ ∘ₖ Kernel.const Unit (sourceRadialProbability c r)) ()) :=
    Integrable.of_bound fm.aestronglyMeasurable M (ae_of_all _ fb)
  rw [Kernel.integral_comp hi, Kernel.const_apply]

def harmonicBorelExtension {Ω : Set E} (κ : Kernel Ω (frontier Ω))
    (f : frontier Ω → ℝ) (x : E) : ℝ := by
  classical
  exact if h : x ∈ Ω then ∫ z, f z ∂κ ⟨x,h⟩ else 0

theorem harmonicBorelExtension_measurable {Ω : Set E} (oΩ : IsOpen Ω)
    (κ : Kernel Ω (frontier Ω)) {f : frontier Ω → ℝ} (fm : Measurable f) :
    Measurable (harmonicBorelExtension κ f) := by
  classical
  let g (x : Ω) := ∫ z, f z ∂κ x
  have gm : Measurable g := fm.stronglyMeasurable.integral_kernel.measurable
  have H := (MeasurableEmbedding.subtype_coe oΩ.measurableSet).measurable_extend
    gm (measurable_const (a := (0:ℝ)))
  convert H using 1
  funext x
  by_cases hx : x ∈ Ω
  · let y : Ω := ⟨x,hx⟩
    change harmonicBorelExtension κ f (y:E) = Function.extend Subtype.val g (fun _ ↦ 0) y
    rw [Subtype.val_injective.extend_apply]
    exact dif_pos hx
  · rw [harmonicBorelExtension, dif_neg hx, Function.extend_apply' _ _ _]
    rintro ⟨y,rfl⟩
    exact hx y.property

theorem harmonicBorelExtension_smooth {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B) (hd : 0 < d)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
        (∫ z, f z ∂κ x) = v x)
    {f : frontier Ω → ℝ} (fm : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (fb : ∀ z, ‖f z‖ ≤ M) :
    ContDiffOn ℝ ∞ (harmonicBorelExtension κ f) Ω := by
  classical
  let u := harmonicBorelExtension κ f
  have uM : ∀ x, ‖u x‖ ≤ M := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [show u x = ∫ z, f z ∂κ ⟨x,hx⟩ from dif_pos hx]
      simpa [measureReal_def] using (norm_integral_le_of_norm_le_const (μ := κ ⟨x,hx⟩) (ae_of_all _ fb))
    · rw [show u x = 0 from dif_neg hx, norm_zero]
      exact hM
  have uInt : Integrable u ℒ := by
    have hrest : Integrable u ((ℒ).restrict (Metric.closedBall (0:E) B)) := by
      letI : IsFiniteMeasure ((ℒ).restrict (Metric.closedBall (0:E) B)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0:E) B).measure_lt_top⟩
      exact Integrable.of_bound (harmonicBorelExtension_measurable oΩ κ fm).aestronglyMeasurable
        M (ae_of_all _ uM)
    have eq : (Metric.closedBall (0:E) B).indicator u = u := by
      funext x
      by_cases h : x ∈ Metric.closedBall (0:E) B
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h]
        exact (dif_neg (fun hx ↦ h (oSub hx)) : u x = 0).symm
    have I : Integrable ((Metric.closedBall (0:E) B).indicator u) ℒ :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hrest
    simpa only [eq] using I
  intro x hx
  obtain ⟨δ,d0,D⟩ := Metric.isOpen_iff.mp oΩ x hx
  let r := δ/4
  have r0 : 0 < r := by dsimp [r]; positivity
  have S (y : E) (hy : y ∈ Metric.ball x r) : Metric.closedBall y (2*r) ⊆ Ω := by
    intro z hz
    apply D
    have d1 : dist y x < r := hy
    have d2 : dist z y ≤ 2*r := hz
    change dist z x < δ
    dsimp [r] at d1 d2
    linarith [dist_triangle z y x]
  have e : u =ᶠ[𝓝 x] normalizedRadialAverage (d := d) u r := by
    filter_upwards [Metric.ball_mem_nhds x r0] with y hy
    have yo : y ∈ Ω := S y hy (Metric.mem_closedBall_self (by positivity))
    let c : Ω := ⟨y,yo⟩
    have cb : Metric.closedBall (c:E) r ⊆ Ω :=
      (Metric.closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans (S y hy)
    rw [show u y = ∫ z, f z ∂κ c from dif_pos yo,
      source_boundary_harmonic_borel_radial oΩ hB oSub hd κ rep fm fb c r0 (by linarith) (S y hy)]
    have I := sourceRadialProbability_integral oΩ c r0 u
    have H : ∀ z : Ω, u z = ∫ b, f b ∂κ z := fun z ↦ dif_pos z.property
    simp only [H] at I
    rw [I]
    unfold normalizedRadialAverage
    have az : ∀ᵐ z ∂ℒ, z ∉ Ω → normalizedRadialDensity (d := d) (c:E) r z * u z = 0 := by
      refine ae_of_all _ (fun z hz ↦ ?_)
      have Z : normalizedRadialDensity (d := d) (c:E) r z = 0 := by
        by_contra P
        exact hz (cb (normalizedRadialDensity_support (d := d) r0 (c:E) P))
      rw [Z,zero_mul]
    exact setIntegral_eq_integral_of_ae_compl_eq_zero az
  have CD : ContDiffAt ℝ ∞ (normalizedRadialAverage (d := d) u r) x :=
    (normalizedRadialAverage_smooth (d := d) uInt.locallyIntegrable r0).contDiffAt
  exact (CD.congr_of_eventuallyEq e).contDiffWithinAt

#print axioms normalizedRadialDensity_nonneg
#print axioms sourceRadialProbability_integral
#print axioms sourceRadialProbability_isProbabilityMeasure
#print axioms SmoothDirichletTrace.radial_representation
#print axioms source_boundary_harmonic_radial_kernel_eq
#print axioms source_boundary_harmonic_borel_radial
#print axioms harmonicBorelExtension_measurable
#print axioms harmonicBorelExtension_smooth
end
end WassersteinHarmonicMapUniqueness
