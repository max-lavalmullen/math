import MathProofs.WassersteinBalancedMomentError

/-! Along arbitrary shrinking interior regularizers the exact balanced
moment converges to the continuous plaque-law moment. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory Function
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2000000
variable {q : ℕ}
local notation "Y" => Coord q

theorem phase_balanced_moments_tendsto {I : Type*} {F : Filter I}
    {s t : ℝ} (l : Kernel ℝ Y) [IsMarkovKernel l]
    {K : Set Y} (cK : IsCompact K) (β : ℝ → ProbabilityMeasure K)
    (cβ : ContinuousOn β (Icc 0 s)) (tJ : t ∈ Icc 0 s)
    (agree : ∀ᵐ u ∂phaseLineTime s, confinedLaw (β u) = l u)
    {ε τ δ : I → ℝ} (e0 : Tendsto ε F (𝓝 0)) (τ0 : Tendsto τ F (𝓝 0))
    (d0 : Tendsto δ F (𝓝 0))
    (ht : ∀ᶠ i in F, ε i < t ∧ t+ε i ≤ s)
    {η : I → ℝ → ℝ} (ηc : ∀ i, Continuous (η i)) (ηk : ∀ i, HasCompactSupport (η i))
    (η0 : ∀ i u, 0 ≤ η i u) (ηn : ∀ i, (∫ u, η i u ∂volume) = 1)
    (ηS : ∀ i u, u ∉ Icc (-ε i) (ε i) → η i u = 0)
    {χ : I → Y → ℝ} (χc : ∀ i, Continuous (χ i)) (χk : ∀ i, HasCompactSupport (χ i))
    (χ0 : ∀ i z, 0 ≤ χ i z) (χn : ∀ i, (∫ z, χ i z ∂volume) = 1)
    (χS : ∀ i, tsupport (χ i) ⊆ Metric.closedBall 0 (τ i))
    {c f : Y → ℝ} (cc : Continuous c) (ci : Integrable c volume) (c0 : ∀ z, 0 ≤ c z)
    (fc : Continuous f) (fk : HasCompactSupport f)
    (d01 : ∀ᶠ i in F, 0 ≤ δ i ∧ δ i ≤ 1) :
    let ρ := (phaseLineTime s).compProd l
    Tendsto (fun i ↦ ∫ z, f z ∂(volume.withDensity fun z ↦ ENNReal.ofReal
      (phaseBalancedDensity ρ (η i) (χ i) c (δ i) (t,z)))) F
      (𝓝 (∫ z, f z ∂confinedLaw (β t))) := by
  intro ρ
  let M (u : ℝ) := ∫ z, f z ∂confinedLaw (β u)
  let C := ∫ z, c z*f z ∂volume
  have hc : ContinuousOn M (Icc 0 s) := (continuous_compact_law_integral cK f fc).comp_continuousOn cβ
  apply Metric.tendsto_nhds.mpr
  intro E hE
  have hE₄ : 0 < E/4 := by positivity
  obtain ⟨r,r0,rs⟩ := spatial_smoothed_test_uniform_error (volume : Measure Y) fc fk hE₄
  obtain ⟨R,R0,rt⟩ := Metric.continuousWithinAt_iff.mp (hc t tJ) _ hE₄
  have J (i : I) (hi : ε i < R) (u : ℝ) (hu : u ∈ Ioc 0 s)
      (hu' : t-u ∈ Icc (-ε i) (ε i)) : |M u - M t| ≤ E/4 := by
    have q : dist u t < R := by
      rw [Real.dist_eq,abs_sub_comm]
      exact (abs_le.mpr hu').trans_lt hi
    exact le_of_lt (by simpa only [Real.dist_eq] using rt ⟨hu.1.le,hu.2⟩ q)
  have mix : Tendsto (fun i ↦ δ i*|C-M t|) F (𝓝 0) := by
    simpa only [zero_mul] using d0.mul_const |C-M t|
  filter_upwards [ht,d01,τ0 (gt_mem_nhds r0),e0 (gt_mem_nhds R0),
    mix (gt_mem_nhds hE₄)] with i hi hd hτ he hm
  have S : ∀ y, |spatialSmoothedTest volume (χ i) f y-f y| ≤ E/4 :=
    rs (χ i) ((χc i).integrable_of_hasCompactSupport (χk i)) (χ0 i) (χn i)
      (fun y hy ↦ (Metric.mem_closedBall.mp (χS i hy)).trans_lt hτ)
  have P := phase_balanced_moment_error l β agree (ηc i) (ηk i) (η0 i) (ηn i)
    (ηS i) hi.1 hi.2 (χc i) (χk i) (χ0 i) (χn i) cc ci c0 fc fk S (J i he) hd.1 hd.2
  rw [Real.dist_eq]
  refine P.trans_lt ?_
  have b : (1-δ i)*(E/4+E/4) ≤ E/4+E/4 := by
    apply mul_le_of_le_one_left (by positivity)
    linarith [hd.1]
  change (1-δ i)*(E/4+E/4)+δ i*|C-M t| < E
  change δ i*|C-M t| < E/4 at hm
  linarith

#print axioms phase_balanced_moments_tendsto
end
end WassersteinHarmonicMapUniqueness
