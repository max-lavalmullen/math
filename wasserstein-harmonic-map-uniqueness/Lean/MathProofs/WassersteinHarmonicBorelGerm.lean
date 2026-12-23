import MathProofs.WassersteinSignedKernelTests

/-! The bounded-Borel extension is locally a fixed convolution. -/
open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped Topology ContDiff ENNReal Convolution
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 400000
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem harmonicBorelExtension_integrable {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (oSub : Ω ⊆ Metric.closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    {f : frontier Ω → ℝ} (fm : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (fb : ∀ z, ‖f z‖ ≤ M)
    :
    Integrable (harmonicBorelExtension κ f) ℒ := by
  classical
  let u := harmonicBorelExtension κ f
  have uM : ∀ x, ‖u x‖ ≤ M := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [show u x = ∫ z, f z ∂κ ⟨x,hx⟩ from dif_pos hx]
      simpa [measureReal_def] using (norm_integral_le_of_norm_le_const (μ := κ ⟨x,hx⟩) (ae_of_all _ fb))
    · rw [show u x = 0 from dif_neg hx, norm_zero]
      exact hM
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

theorem harmonicBorelExtension_radial_germ {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B) (hd : 0 < d)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
        (∫ z, f z ∂κ x) = v x)
    {f : frontier Ω → ℝ} (fm : Measurable f) {M : ℝ} 
    (fb : ∀ z, ‖f z‖ ≤ M)
    {x : E} {r : ℝ} (r0 : 0 < r)
    (S : ∀ y ∈ Metric.ball x r, Metric.closedBall y (2*r) ⊆ Ω) :
    harmonicBorelExtension κ f =ᶠ[𝓝 x]
      normalizedRadialAverage (d := d) (harmonicBorelExtension κ f) r := by
  classical
  let u := harmonicBorelExtension κ f
  filter_upwards [Metric.ball_mem_nhds x r0] with y hy
  have yo : y ∈ Ω := S y hy (Metric.mem_closedBall_self (by positivity))
  let c : Ω := ⟨y,yo⟩
  change u y = normalizedRadialAverage (d := d) u r y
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

#print axioms harmonicBorelExtension_integrable
#print axioms harmonicBorelExtension_radial_germ
end
end WassersteinHarmonicMapUniqueness
