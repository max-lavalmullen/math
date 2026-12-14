import MathProofs.WassersteinHarmonicBorelGerm

/-! For the canonical harmonic kernel, every bounded Borel datum, not
only smooth traces, has a genuinely classical harmonic extension. -/
open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped Topology ContDiff ENNReal Convolution
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem smooth_laplacian_continuous {k : E → ℝ} (h : ContDiff ℝ ∞ k) :
    Continuous (Δ k) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  refine continuous_finset_sum _ (fun i _ ↦ ?_)
  have hc := (contDiff_infty.mp h 2).continuous_iteratedFDeriv'
  fun_prop

theorem laplacian_eq_zero_outside_tsupport {k : E → ℝ} {x : E}
    (hx : x ∉ tsupport k) : Δ k x = 0 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  have z : iteratedFDeriv ℝ 2 k x = 0 := by
    by_contra nz
    exact hx (support_iteratedFDeriv_subset 2 nz)
  simp [z]

theorem normalizedInteriorKernel_tsupport {r : ℝ} (hr : 0 < r) :
    tsupport (normalizedInteriorKernel (d := d) r) ⊆ Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  apply normalizedRadialDensity_support (d := d) hr (0:E)
  simpa [normalizedInteriorKernel, normalizedRadialDensity] using hx

theorem harmonicBorelExtension_laplacian_formula {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B) (hd : 0 < d)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
      (∫ z, f z ∂κ x) = v x)
    {f : frontier Ω → ℝ} (fm : Measurable f) {M : ℝ} (M0 : 0 ≤ M) (fb : ∀ z, ‖f z‖ ≤ M)
    {c : E} {r : ℝ} (r0 : 0 < r)
    (S : ∀ y ∈ Metric.ball c r, Metric.closedBall y (2*r) ⊆ Ω) :
    Δ (harmonicBorelExtension κ f) c =
      ∫ a : Ω, Δ (normalizedInteriorKernel (d := d) r) (c-(a:E)) *
          (∫ z, f z ∂κ a) ∂((ℒ).comap (Subtype.val : Ω → E)) := by
  classical
  let u := harmonicBorelExtension κ f
  let k := normalizedInteriorKernel (d := d) r
  let w (a : E) := Δ k (c-a)
  have g := harmonicBorelExtension_radial_germ oΩ hB oSub hd κ rep fm fb r0 S
  have L := (laplacian_congr_nhds g).eq_of_nhds
  change Δ u c = _
  rw [L,normalizedRadialAverage_eq_convolution,
    compact_convolution_laplacian (harmonicBorelExtension_integrable oΩ oSub κ fm M0 fb).locallyIntegrable
      (normalizedInteriorKernel_smooth (d := d) r) (normalizedInteriorKernel_compact (d := d) r0)]
  have I : (∫ a : Ω, w a * u a ∂((ℒ).comap (Subtype.val : Ω → E))) =
      ∫ a in Ω, w a * u a :=
    integral_subtype_comap (μ := ℒ) oΩ.measurableSet (fun a : E ↦ w a * u a)
  have eq (a : Ω) : u a = ∫ z, f z ∂κ a := dif_pos a.property
  simp_rw [eq] at I
  change (∫ a, u a * w a) = ∫ a : Ω, w a * (∫ z, f z ∂κ a) ∂((ℒ).comap (Subtype.val : Ω → E))
  rw [I]
  simp_rw [mul_comm (u _)]
  symm
  have small : Metric.closedBall c r ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans
      (S c (Metric.mem_ball_self r0))
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  refine ae_of_all _ (fun a ha ↦ ?_)
  have hz : w a = 0 := by
    apply laplacian_eq_zero_outside_tsupport
    intro h
    apply ha
    apply small
    have H := normalizedInteriorKernel_tsupport (d := d) r0 h
    simpa [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using H
  rw [hz,zero_mul]

theorem harmonicBorelExtension_laplacian_zero {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B) (hd : 0 < d)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
      (∫ z, f z ∂κ x) = v x)
    {f : frontier Ω → ℝ} (fm : Measurable f) {M : ℝ} (M0 : 0 ≤ M)
    (fb : ∀ z, ‖f z‖ ≤ M) {c : E} (hc : c ∈ Ω) :
    Δ (harmonicBorelExtension κ f) c = 0 := by
  classical
  obtain ⟨δ,d0,D⟩ := Metric.isOpen_iff.mp oΩ c hc
  let r := δ/4
  have r0 : 0 < r := by dsimp [r]; positivity
  have S (y : E) (hy : y ∈ Metric.ball c r) : Metric.closedBall y (2*r) ⊆ Ω := by
    intro z hz
    apply D
    have d1 : dist y c < r := hy
    have d2 : dist z y ≤ 2*r := hz
    change dist z c < δ
    dsimp [r] at d1 d2
    linarith [dist_triangle z y c]
  rw [harmonicBorelExtension_laplacian_formula oΩ hB oSub hd κ rep fm M0 fb r0 S]
  let k := normalizedInteriorKernel (d := d) r
  let w (a : E) := Δ k (c-a)
  let μ : Measure Ω := (ℒ).comap Subtype.val
  have wc : Continuous w :=
    (smooth_laplacian_continuous (normalizedInteriorKernel_smooth (d := d) r)).comp
      (continuous_const.sub continuous_id)
  have wp : HasCompactSupport w := by
    apply (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro a ha
    by_contra N
    apply ha
    apply laplacian_eq_zero_outside_tsupport
    intro H
    apply N
    have Q := normalizedInteriorKernel_tsupport (d := d) r0 H
    simpa [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using Q
  have wi : Integrable (fun a : Ω ↦ w a) μ :=
    (integrableOn_iff_comap_subtypeVal oΩ.measurableSet).mp
      (wc.integrable_of_hasCompactSupport (μ := ℒ) wp).integrableOn
  have K : IsCompact (frontier Ω) := (isCompact_closedBall (0 : E) B).of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans (closure_minimal oSub Metric.isClosed_closedBall))
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp K
  apply signedKernelMixture_annihilates_borel κ μ (wc.measurable.comp measurable_subtype_coe)
    wi _ (smooth_trace_algebra_dense K) ?_ fm fb
  intro g hg
  obtain ⟨v,V⟩ := smooth_dirichlet_trace_exists oΩ hB oSub hd hg
  have L := harmonicBorelExtension_laplacian_formula oΩ hB oSub hd κ rep
    g.continuous.measurable (norm_nonneg g) g.norm_coe_le_norm r0 S
  change (∫ a : Ω, w a * (∫ z, g z ∂κ a) ∂μ) = 0
  rw [← L]
  have he : harmonicBorelExtension κ (⇑g) =ᶠ[𝓝 c] v := by
    filter_upwards [oΩ.mem_nhds hc] with a ha
    exact (dif_pos ha).trans (rep ⟨a,ha⟩ g v V)
  obtain ⟨_,_,_,_,_,_,hv,_⟩ := V
  exact (laplacian_congr_nhds he).eq_of_nhds.trans (hv c hc).2.eq_of_nhds

theorem harmonicBorelExtension_harmonicOnNhd {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B) (hd : 0 < d)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
      (∫ z, f z ∂κ x) = v x)
    {f : frontier Ω → ℝ} (fm : Measurable f) {M : ℝ} (M0 : 0 ≤ M)
    (fb : ∀ z, ‖f z‖ ≤ M) : HarmonicOnNhd (harmonicBorelExtension κ f) Ω := by
  intro c hc
  refine ⟨?_,?_⟩
  · have hs := harmonicBorelExtension_smooth oΩ hB oSub hd κ rep fm M0 fb
    exact ((contDiffOn_infty.mp hs 2) c hc).contDiffAt (oΩ.mem_nhds hc)
  · filter_upwards [oΩ.mem_nhds hc] with a ha
    exact harmonicBorelExtension_laplacian_zero oΩ hB oSub hd κ rep fm M0 fb ha

#print axioms smooth_laplacian_continuous
#print axioms laplacian_eq_zero_outside_tsupport
#print axioms normalizedInteriorKernel_tsupport
#print axioms harmonicBorelExtension_laplacian_formula
#print axioms harmonicBorelExtension_laplacian_zero
#print axioms harmonicBorelExtension_harmonicOnNhd
end
end WassersteinHarmonicMapUniqueness
