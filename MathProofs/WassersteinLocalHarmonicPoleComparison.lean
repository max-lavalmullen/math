import MathProofs.WassersteinBallDirichletSolution

/-! A uniform local change of pole from the exact radial mean kernel.
This is an interior Harnack step, not the boundary change-of-pole
formula or a harmonic-measure surface estimate. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem local_radial_density_fixed_ratio_comparison (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y z : SourceEuclidean d) (r : ℝ), 0 < r → dist x y ≤ r →
      normalizedRadialDensity x r z ≤ C * normalizedRadialDensity y (4*r) z := by
  let S := Metric.closedBall (0:SourceEuclidean d) (1/2)
  have sn : S.Nonempty := ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨p,hp,mp⟩ := (isCompact_closedBall (0:SourceEuclidean d) (1/2:ℝ)).exists_isMinOn sn
    (harmonicRadialKernel_smooth.continuous.continuousOn : ContinuousOn harmonicRadialKernel S)
  let m := harmonicRadialKernel p
  have pbd : ‖p‖ ≤ 1/2 := by simpa only [S,Metric.mem_closedBall,dist_zero_right] using hp
  have m0 : 0 < m := by
    change 0 < expNegInvGlue (1-‖p‖^2)
    exact expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg p])
  let C : ℝ := 4^d/m
  have c0 : 0 < C := by dsimp [C]; positivity
  refine ⟨C,c0,?_⟩
  intro x y z r r0 hxy
  by_cases hz : z ∈ Metric.closedBall x r
  · have yz : ‖z-y‖ ≤ 2*r := by
      rw [← dist_eq_norm]
      exact (dist_triangle z x y).trans (by linarith [Metric.mem_closedBall.mp hz])
    have scaled : (4*r)⁻¹ • (z-y) ∈ S := by
      rw [show S = Metric.closedBall (0:SourceEuclidean d) (1/2) from rfl,Metric.mem_closedBall,
        dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
        inv_mul_eq_div,div_le_iff₀ (by positivity : 0 < 4*r)]
      linarith
    have ml : m ≤ harmonicRadialKernel ((4*r)⁻¹ • (z-y)) := mp scaled
    unfold normalizedRadialDensity radialKernelScale
    simp only [zpow_neg,zpow_natCast]
    have J : 0 ≤ (radialKernelMass d)⁻¹ := inv_nonneg.mpr (radialKernelMass_pos d).le
    calc
      _ ≤ (radialKernelMass d)⁻¹ * ((r^d)⁻¹ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (harmonicRadialKernel_le_one _)
          (inv_nonneg.mpr (pow_nonneg r0.le _))) J
      _ = C * ((radialKernelMass d)⁻¹ * (((4*r)^d)⁻¹*m)) := by
        dsimp only [C]
        rw [mul_pow]
        field_simp [r0.ne',m0.ne',(radialKernelMass_pos d).ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ml (inv_nonneg.mpr (pow_nonneg (by positivity) _))) J) c0.le
  · have z0 : normalizedRadialDensity x r z = 0 := by
      by_contra h
      exact hz (normalizedRadialDensity_support r0 x h)
    rw [z0]
    exact mul_nonneg c0.le (normalizedRadialDensity_nonneg (by positivity) _ _)

theorem local_harnack_of_interior_radial_mean (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (SourceEuclidean d)} {u : SourceEuclidean d → ℝ},
        HasInteriorRadialMean Ω u → Integrable u volume → (∀ z, 0 ≤ u z) →
      ∀ (x y : SourceEuclidean d) (r : ℝ), 0 < r → dist x y ≤ r →
        Metric.closedBall y (5*r) ⊆ Ω → u x ≤ C*u y := by
  obtain ⟨C,c0,H⟩ := local_radial_density_fixed_ratio_comparison d
  refine ⟨C,c0,?_⟩
  intro Ω u mean iu nu x y r r0 xy sub
  have bxy : Metric.closedBall x (2*r) ⊆ Metric.closedBall y (5*r) := by
    intro z hz
    exact Metric.mem_closedBall.mpr ((dist_triangle z x y).trans (by
      linarith [Metric.mem_closedBall.mp hz]))
  have mx := mean x (sub (bxy (Metric.mem_closedBall_self (by positivity)))) r (2*r) r0 (by linarith)
    (bxy.trans sub)
  have my := mean y (sub (Metric.mem_closedBall_self (by positivity))) (4*r) (5*r)
    (by positivity) (by linarith) sub
  have int (w : SourceEuclidean d) (t : ℝ) (t0 : 0 < t) :
      Integrable (fun z ↦ normalizedRadialDensity w t z * u z) volume :=
    iu.bdd_mul (normalizedRadialDensity_continuous w t).aestronglyMeasurable
      ⟨_,fun z ↦ by simpa only [Real.norm_eq_abs] using normalizedRadialDensity_bound t0 w z⟩
  rw [mx,my,normalizedRadialAverage,normalizedRadialAverage,← integral_const_mul]
  apply integral_mono (int x r r0) ((int y (4*r) (by positivity)).const_mul C)
  intro z
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (H x y z r r0 xy) (nu z)

theorem canonical_harmonic_local_pole_comparison (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set (SourceEuclidean d)} (oΩ : IsOpen Ω)
      {B : ℝ}, 0 ≤ B → Ω ⊆ Metric.closedBall 0 B → 0 < d →
      ∀ (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ],
        (∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : SourceEuclidean d → ℝ), SmoothDirichletTrace Ω f v →
          (∫ z, f z ∂κ x) = v x) →
      ∀ (x y : Ω) (r : ℝ), 0 < r → dist (x:SourceEuclidean d) y ≤ r →
        Metric.closedBall (y:SourceEuclidean d) (5*r) ⊆ Ω →
      ∀ S, MeasurableSet S → (κ x).real S ≤ C*(κ y).real S := by
  classical
  obtain ⟨C,c0,H⟩ := local_harnack_of_interior_radial_mean d
  refine ⟨C,c0,?_⟩
  intro Ω oΩ B B0 sub d0 κ mk rep x y r r0 xy br S ms
  let f : frontier Ω → ℝ := S.indicator (fun _ ↦ 1)
  have fm : Measurable f := measurable_const.indicator ms
  have fb (z : frontier Ω) : ‖f z‖ ≤ 1 := by by_cases h : z ∈ S <;> simp [f,h]
  let u := harmonicBorelExtension κ f
  have um := kernel_extension_hasInteriorRadialMean oΩ B0 sub d0 κ rep fm fb
  have N (z : Ω) : u z = (κ z).real S := by
    have eq : u z = ∫ y, f y ∂κ z := dif_pos z.property
    rw [eq,show f = S.indicator (fun _ ↦ (1:ℝ)) from rfl, integral_indicator ms,integral_const,
      measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
  have nz (z : SourceEuclidean d) (hz : z ∉ Ω) : u z = 0 := by
    change harmonicBorelExtension κ f z = 0
    rw [harmonicBorelExtension,dif_neg hz]
  have p (z : SourceEuclidean d) : 0 ≤ u z := by
    by_cases hz : z ∈ Ω
    · rw [show u z = (κ ⟨z,hz⟩).real S from N ⟨z,hz⟩]
      exact measureReal_nonneg
    · exact le_of_eq (nz z hz).symm
  have fin : (volume : Measure (SourceEuclidean d)) Ω < ⊤ :=
    (measure_mono sub).trans_lt (isCompact_closedBall (0:SourceEuclidean d) B).measure_lt_top
  letI : IsFiniteMeasure ((volume : Measure (SourceEuclidean d)).restrict Ω) :=
    ⟨by simpa only [restrict_apply_univ] using fin⟩
  have it : IntegrableOn u Ω (volume : Measure (SourceEuclidean d)) := by
    apply Integrable.of_bound (harmonicBorelExtension_measurable oΩ κ fm).aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem oΩ.measurableSet] with z hz
    change ‖u z‖ ≤ 1
    rw [show u z = (κ ⟨z,hz⟩).real S from N ⟨z,hz⟩,Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _) : (κ ⟨z,hz⟩).real S ≤ (κ ⟨z,hz⟩).real univ).trans
      (by simp [measureReal_def])
  have Ie : Ω.indicator u = u := by
    funext z
    by_cases hz : z ∈ Ω
    · exact indicator_of_mem hz _
    · exact (indicator_of_notMem hz _).trans (nz z hz).symm
  have iu : Integrable u (volume : Measure (SourceEuclidean d)) := by
    simpa only [Ie] using it.integrable_indicator oΩ.measurableSet
  have le := H (u:=u) um iu p x y r r0 xy br
  rwa [N x,N y] at le

#print axioms local_radial_density_fixed_ratio_comparison
#print axioms local_harnack_of_interior_radial_mean
#print axioms canonical_harmonic_local_pole_comparison
end
end WassersteinHarmonicMapUniqueness
