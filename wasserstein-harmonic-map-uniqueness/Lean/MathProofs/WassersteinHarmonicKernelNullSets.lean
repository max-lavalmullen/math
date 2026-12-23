import MathProofs.WassersteinHarmonicKernelMean

/-! Any two interior poles on a connected source give the same boundary
null sets. This is not absolute continuity with respect to surface measure. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem normalizedRadialDensity_pos_on_ball {r : ℝ} (hr : 0 < r) {c y : E}
    (hy : y ∈ Metric.ball c r) : 0 < normalizedRadialDensity (d := d) c r y := by
  have h : ‖y-c‖ < r := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
  have H : ‖r⁻¹ • (y-c)‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div]
    exact (div_lt_one hr).mpr h
  exact mul_pos (inv_pos.mpr (radialKernelMass_pos d)) (mul_pos (zpow_pos hr _)
    (expNegInvGlue.pos_of_pos (sub_pos.mpr (by nlinarith [norm_nonneg (r⁻¹ • (y-c))]))))

theorem source_boundary_harmonic_same_null_sets {Ω : Set E} (oΩ : IsOpen Ω)
    (pre : IsPreconnected Ω) {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B)
    (hd : 0 < d) (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
        (∫ z, f z ∂κ x) = v x)
    (x y : Ω) : κ y ≪ κ x := by
  classical
  intro S x0
  -- Work with a measurable null superset, so the indicator is Borel.
  obtain ⟨T,ST,tm,T0⟩ := exists_measurable_superset_of_null x0
  suffices H : κ y T = 0 from measure_mono_null ST H
  let f : frontier Ω → ℝ := T.indicator (fun _ ↦ 1)
  have fm : Measurable f := measurable_const.indicator tm
  have fb : ∀ z, ‖f z‖ ≤ 1 := fun z ↦ by by_cases h : z ∈ T <;> simp [f,h]
  have f0 : ∀ z, 0 ≤ f z := fun z ↦ by by_cases h : z ∈ T <;> simp [f,h]
  let u := harmonicBorelExtension κ f
  have um : Measurable u := harmonicBorelExtension_measurable oΩ κ fm
  have uc : ContinuousOn u Ω :=
    (harmonicBorelExtension_smooth oΩ hB oSub hd κ rep fm zero_le_one fb).continuousOn
  have U (w : Ω) : u w = (κ w).real T := by
    change (if h : (w:E) ∈ Ω then ∫ z, f z ∂κ ⟨w,h⟩ else 0) = _
    rw [dif_pos w.property]
    simp [f, integral_indicator tm]
  have nonneg (w : E) : 0 ≤ u w := by
    by_cases h : w ∈ Ω
    · rw [show u w = ∫ z, f z ∂κ ⟨w,h⟩ from dif_pos h]
      exact integral_nonneg f0
    · simpa [u,harmonicBorelExtension,h]
  have ub (w : E) : ‖u w‖ ≤ 1 := by
    by_cases h : w ∈ Ω
    · rw [show u w = ∫ z, f z ∂κ ⟨w,h⟩ from dif_pos h]
      simpa [measureReal_def] using (norm_integral_le_of_norm_le_const
        (μ := κ ⟨w,h⟩) (ae_of_all _ fb))
    · simp [u,harmonicBorelExtension,h]
  let Z : Set Ω := {w | u w = 0}
  have cl : IsClosed Z := isClosed_eq (continuousOn_iff_continuous_restrict.mp uc) continuous_const
  have op : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro c c0
    obtain ⟨δ,d0,D⟩ := Metric.isOpen_iff.mp oΩ c c.property
    let r := δ/4
    have r0 : 0 < r := by dsimp [r]; positivity
    have R2 : Metric.closedBall (c:E) (2*r) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans D
    have cb : Metric.closedBall (c:E) r ⊆ Ω :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans R2
    have I := source_boundary_harmonic_borel_radial oΩ hB oSub hd κ rep fm fb c r0
      (by linarith : r < 2*r) R2
    have Hu : ∀ w : Ω, u w = ∫ z, f z ∂κ w := fun w ↦ dif_pos w.property
    simp_rw [← Hu, sourceRadialProbability_integral oΩ c r0 u] at I
    let j (z : E) := normalizedRadialDensity (d := d) (c:E) r z * u z
    have j0 : ∀ᵐ z ∂ℒ, z ∉ Ω → j z = 0 := by
      refine ae_of_all _ (fun z hz ↦ ?_)
      have D : normalizedRadialDensity (d := d) (c:E) r z = 0 := by
        by_contra P
        exact hz (cb (normalizedRadialDensity_support (d := d) r0 (c:E) P))
      exact mul_eq_zero_of_left D _
    have J : ∫ z, j z = 0 := by
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero j0]
      exact I.symm.trans c0
    have dc := normalizedRadialDensity_continuous (d := d) (c:E) r
    have di : Integrable (normalizedRadialDensity (d := d) (c:E) r) ℒ :=
      dc.integrable_of_hasCompactSupport
      ((isCompact_closedBall (c:E) r).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (normalizedRadialDensity_support (d := d) r0 c) Metric.isClosed_closedBall))
    have ji : Integrable j ℒ := by simpa [j,mul_comm] using di.bdd_mul' um.aestronglyMeasurable (ae_of_all _ ub)
    have az := (integral_eq_zero_iff_of_nonneg
      (show 0 ≤ j from fun z ↦ mul_nonneg (normalizedRadialDensity_nonneg (d := d) r0 _ _) (nonneg z))
      ji).mp J
    have ez := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae az) oΩ
      (dc.continuousOn.mul uc) continuous_const.continuousOn
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (c:E) r0)) ?_
    intro w hw
    exact (mul_eq_zero.mp (ez w.property)).resolve_left
      (normalizedRadialDensity_pos_on_ball (d := d) r0 hw).ne'
  letI := isPreconnected_iff_preconnectedSpace.mp pre
  have all : Z = univ := IsClopen.eq_univ ⟨cl,op⟩ ⟨x,by
    change u x = 0
    rw [U,measureReal_def,T0,ENNReal.toReal_zero]⟩
  have Y : y ∈ Z := all ▸ mem_univ y
  change u y = 0 at Y
  rw [U,measureReal_def,ENNReal.toReal_eq_zero_iff] at Y
  exact Y.resolve_right (measure_ne_top _ _)

#print axioms normalizedRadialDensity_pos_on_ball
#print axioms source_boundary_harmonic_same_null_sets
end
end WassersteinHarmonicMapUniqueness
