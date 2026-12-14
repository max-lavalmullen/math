import MathProofs.WassersteinHarmonicInteriorRepresentative
import MathProofs.WassersteinLocalHarmonicPairing
import MathProofs.WassersteinCompactConvolutionLaplacian

/-! The resulting representative of the original weak harmonic lift
is genuinely classical harmonic throughout the open source. -/
open MeasureTheory Set Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology Convolution InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem interior_radial_average_laplacian_zero {Ω : Set E} {u : E → ℝ} {G : E → E}
    (mu : MemLp u 2 ℒ) (mg : MemLp G 2 ℒ) (Gm : Measurable G)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z u (directionGrad G z))
    (harm : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∫ x, inner ℝ (G x) (gradient η x)) = 0)
    (c : E) {r : ℝ} (hr : 0 < r) (hs : Metric.closedBall c r ⊆ Ω) :
    Δ (normalizedRadialAverage u r) c = 0 := by
  rw [normalizedRadialAverage_eq_convolution]
  let f := normalizedInteriorKernel (d:=d) r
  have sm : ContDiff ℝ ∞ f := normalizedInteriorKernel_smooth r
  have cp : HasCompactSupport f := normalizedInteriorKernel_compact hr
  rw [compact_convolution_laplacian (mu.locallyIntegrable (by norm_num)) sm cp]
  let ψ : E → ℝ := fun y ↦ f (c-y)
  have qsm : ContDiff ℝ ∞ ψ := sm.comp (contDiff_const.sub contDiff_id)
  have qcp : HasCompactSupport ψ := cp.comp_homeomorph (Homeomorph.subLeft c)
  have qs : tsupport ψ ⊆ Ω := by
    refine (closure_minimal ?_ Metric.isClosed_closedBall).trans hs
    intro y hy
    by_contra h
    have R : r ≤ ‖c-y‖ := by
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at h
      exact (lt_of_not_ge h).le
    exact hy (by simp [ψ,f,normalizedInteriorKernel,radialKernelScale_zero hr R])
  have hw := weak_harmonic_annihilates_laplace mu mg Gm weak harm qsm qcp qs
  have eL (y : E) : Δ ψ y = Δ f (c-y) :=
    laplacian_reflected_test (contDiff_infty.mp sm 2) c y
  simpa only [eL] using hw

theorem interior_weak_harmonic_classical_representative {Ω : Set E} (ho : IsOpen Ω)
    {u : E → ℝ} {G : E → E} (mu : MemLp u 2 ℒ) (mg : MemLp G 2 ℒ) (Gm : Measurable G)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z u (directionGrad G z))
    (harm : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∫ x, inner ℝ (G x) (gradient η x)) = 0) :
    ∃ v : E → ℝ, HarmonicOnNhd v Ω ∧ v =ᵐ[(ℒ).restrict Ω] u ∧
      ∀ c ∈ Ω, ∀ r R : ℝ, 0 < r → r < R → Metric.closedBall c R ⊆ Ω →
        v c = normalizedRadialAverage u r c := by
  obtain ⟨v,vs,va,ve⟩ := interior_weak_harmonic_smooth_representative ho mu mg Gm weak harm
  refine ⟨v,?_,va,ve⟩
  intro x hx
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp ho x hx
  let r := δ/4
  have hr : 0 < r := by dsimp [r]; positivity
  have B : ∀ y ∈ Metric.ball x r, Metric.closedBall y (2*r) ⊆ Ω := by
    intro y hy z hz
    apply hs
    have d1 : dist y x < r := hy
    have d2 : dist z y ≤ 2*r := hz
    change dist z x < δ
    dsimp [r] at d1 d2
    linarith [dist_triangle z y x]
  have eV : v =ᶠ[𝓝 x] normalizedRadialAverage u r := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have yo : y ∈ Ω := B y hy (Metric.mem_closedBall_self (by positivity))
    exact ve y yo r (2*r) hr (by linarith) (B y hy)
  refine ⟨((contDiff_infty.mp
    (normalizedRadialAverage_smooth (mu.locallyIntegrable (by norm_num)) hr) 2).contDiffAt.congr_of_eventuallyEq eV),?_⟩
  refine (laplacian_congr_nhds eV).trans ?_
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact interior_radial_average_laplacian_zero mu mg Gm weak harm y hr
    ((Metric.closedBall_subset_closedBall (by linarith)).trans (B y hy))

theorem actual_graph_harmonic_representative {Ω : Set E} (hΩ : IsOpen Ω)
    (u : zeroDirichletGraph (Set.univ : Set E))
    (harm : ∀ c : zeroDirichletGraph Ω,
      (∫ x in Ω, inner ℝ (u.val.2 x) (c.val.2 x)) = 0) :
    ∃ v : E → ℝ, HarmonicOnNhd v Ω ∧ v =ᵐ[(ℒ).restrict Ω] (⇑u.val.1) ∧
      ∀ c ∈ Ω, ∀ r R : ℝ, 0 < r → r < R → Metric.closedBall c R ⊆ Ω →
        v c = normalizedRadialAverage (⇑u.val.1) r c := by
  have w (z : E) : weakDirectionalDerivative ℒ Ω z (⇑u.val.1) (directionGrad (⇑u.val.2) z) := by
    intro f fs fc _
    exact dirichletGraph_actual_weak_gradient u z f fs fc (subset_univ _)
  refine interior_weak_harmonic_classical_representative hΩ (Lp.memLp u.val.1)
    (Lp.memLp u.val.2) (Lp.stronglyMeasurable u.val.2).measurable w ?_
  intro ψ sm cp supp
  let m := smooth_gradient_l2 sm cp
  let c : zeroDirichletGraph Ω :=
    ⟨((smooth_test_l2 sm cp).toLp ψ,m.toLp _),
      subset_closure (show _ ∈ smoothScalarGradientGraph Ω from ⟨ψ,sm,cp,supp,rfl⟩)⟩
  have e : (∫ x in Ω, inner ℝ (u.val.2 x) (c.val.2 x)) =
      ∫ x in Ω, inner ℝ (u.val.2 x) (gradient ψ x) := by
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_le_self (s := Ω)) m.coeFn_toLp] with x hx
    change m.toLp _ x = gradient ψ x at hx
    rw [show c.val.2 x = m.toLp _ x from rfl,hx]
  have iz : ∀ᵐ x ∂ℒ, x ∉ Ω → inner ℝ (u.val.2 x) (gradient ψ x) = 0 := by
    apply Eventually.of_forall
    intro x hx
    have q : x ∉ tsupport ψ := fun h ↦ hx (supp h)
    rw [gradient,fderiv_of_notMem_tsupport ℝ q,map_zero,inner_zero_right]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero iz, ← e]
  exact harm c

#print axioms actual_graph_harmonic_representative
#print axioms interior_radial_average_laplacian_zero
#print axioms interior_weak_harmonic_classical_representative
end
end WassersteinHarmonicMapUniqueness
