import MathProofs.WassersteinZeroBoundaryApproximation
import MathProofs.WassersteinCanonicalGreenDomainGap
import MathProofs.WassersteinCanonicalGreenWeakFluxLimit

/-! Boundary convergence for genuine inner chart approximants. Compactness of the original
    frontier supplies the uniform collar bound from the checked zero trace, and the common
    singularity is canceled by the Green-gap maximum principle. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
open MathProofs.WassersteinZeroBoundaryApproximation
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem canonicalGreenCandidate_zero_trace_within {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ) (p : Ω) :
    ∀ y ∈ frontier Ω, Tendsto (canonicalGreenCandidate oΩ κ p) (𝓝[Ω] y) (𝓝 0) := by
  classical
  obtain ⟨_,Gby,_⟩ := canonicalGreenCandidate_dirichlet_properties oΩ bΩ ch R0 sub κ rep p
  intro y hy
  let q (z : E) : Ω := if hz : z ∈ Ω then ⟨z,hz⟩ else p
  have eq : (fun z ↦ (q z:E)) =ᶠ[𝓝[Ω] y] id :=
    (show ∀ᶠ z in 𝓝[Ω] y, z ∈ Ω from self_mem_nhdsWithin).mono fun z hz ↦ by simp [q,hz]
  have idT : Tendsto (id : E → E) (𝓝[Ω] y) (𝓝 y) := nhdsWithin_le_nhds
  exact (Gby ⟨y,hy⟩ q (idT.congr' eq.symm)).congr'
    (eq.mono fun z hz ↦ congrArg (canonicalGreenCandidate oΩ κ p) hz)

set_option maxHeartbeats 1600000 in
theorem continuous_canonicalGreen_indicator_mul_laplacian {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (p : Ω) {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (away : (p:E) ∉ tsupport f) :
    Continuous (Ω.indicator (fun x ↦ canonicalGreenCandidate oΩ κ p x * Δ f x)) ∧
      tsupport (Ω.indicator (fun x ↦ canonicalGreenCandidate oΩ κ p x * Δ f x)) ⊆ tsupport f := by
  let G := canonicalGreenCandidate oΩ κ p
  let h := Ω.indicator (fun x ↦ G x * Δ f x)
  have ht {x : E} (hx : x ∉ tsupport f) : h x = 0 := by
    by_cases ho : x ∈ Ω <;> simp [h,ho,ambient_laplacian_eq_zero_off_tsupport hx]
  have hG : ContinuousOn G (Ω \ {(p:E)}) := fun x hx =>
    ((canonicalGreenCandidate_dirichlet_properties.{0} oΩ bΩ ch R0 sub κ rep p).1 x hx).1.continuousAt.continuousWithinAt
  have hZ := canonicalGreenCandidate_zero_trace_within oΩ bΩ ch R0 sub κ rep p
  have he : h = fun x ↦ (Ω.indicator G) x * Δ f x := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [h,hx]
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport f
    · have hx' : x ≠ (p:E) := fun hh => away (hh ▸ hx)
      change ContinuousAt h x
      rw [he]
      exact (continuousAt_indicator_of_open_domain oΩ hG hZ hx').mul
        (smooth_laplacian_continuous fs).continuousAt
    · change ContinuousAt h x
      have hn : ∀ᶠ y in 𝓝 x, y ∉ tsupport f := (isClosed_tsupport f).isOpen_compl.mem_nhds hx
      exact continuousAt_const.congr (hn.mono fun _ hz => (ht hz).symm)
  · exact closure_minimal (fun x hx => by by_contra hn; exact hx (ht hn)) (isClosed_tsupport f)

set_option maxHeartbeats 2800000 in
theorem canonical_Green_eventual_uniform_gap_of_frontier_approximation
    {Ω : Set E} {D : ℕ → Set E} (oΩ : IsOpen Ω) (oD : ∀ n, IsOpen (D n))
    (bΩ : Bornology.IsBounded Ω) (cΩ : HasRigidLipschitzBoundaryCharts Ω)
    (cD : ∀ n, HasRigidLipschitzBoundaryCharts (D n))
    (conΩ : IsPreconnected Ω) (hD : ∀ n, D n ⊆ Ω) (nD : ∀ n, D n ≠ univ)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R) (hd : 2 ≤ d+1)
    (κ : ∀ n, Kernel (D n) (frontier (D n))) [∀ n, IsMarkovKernel (κ n)]
    (repκ : ∀ n, CanonicalWeakLiftKernel (κ n))
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (p : E) (pΩ : p ∈ Ω) (pD : ∀ n, p ∈ D n)
    {e : ℕ → ℝ} (eh : Tendsto e atTop (𝓝 0))
    (hfront : ∀ n, ∀ y ∈ frontier (D n), ∃ x ∈ frontier Ω, dist y x ≤ e n)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ x ∈ D n,
      0 ≤ canonicalGreenCandidate oΩ η ⟨p,pΩ⟩ x -
        canonicalGreenCandidate (oD n) (κ n) ⟨p,pD n⟩ x ∧
      canonicalGreenCandidate oΩ η ⟨p,pΩ⟩ x -
        canonicalGreenCandidate (oD n) (κ n) ⟨p,pD n⟩ x ≤ a := by
  have hc : IsCompact (frontier Ω) :=
    bΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have Z := canonicalGreenCandidate_zero_trace_within oΩ bΩ cΩ R0 sub η repη ⟨p,pΩ⟩
  filter_upwards [eventual_frontier_limsup_of_collar_convergence hc Z hD eh hfront ha] with n hn
  intro x hx
  have M := canonicalGreenCandidate_mono_domain (oD n) oΩ bΩ conΩ (hD n) (nD n)
    (cD n) cΩ R0 sub (κ n) (repκ n) η repη ⟨p,pD n⟩ hd x hx
  have A := canonicalGreenCandidate_gap_le_boundary_limsup (oD n) oΩ bΩ (hD n) (nD n)
    (cD n) cΩ R0 sub (κ n) (repκ n) η repη ⟨p,pD n⟩ a hn x hx
  exact ⟨sub_nonneg.mpr M,A⟩

set_option maxHeartbeats 3000000 in
theorem canonical_boundary_pairing_limit_of_chart_exhaustion
    {Ω : Set E} {D : ℕ → Set E} (oΩ : IsOpen Ω) (oD : ∀ n, IsOpen (D n))
    (bΩ : Bornology.IsBounded Ω) (cΩ : HasRigidLipschitzBoundaryCharts Ω)
    (cD : ∀ n, HasRigidLipschitzBoundaryCharts (D n))
    (conΩ : IsPreconnected Ω) (conD : ∀ n, IsPreconnected (D n))
    (hD : ∀ n, D n ⊆ Ω) (nD : ∀ n, D n ≠ univ)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R) (hd : 2 ≤ d+1)
    (κ : ∀ n, Kernel (D n) (frontier (D n))) [∀ n, IsMarkovKernel (κ n)]
    (repκ : ∀ n, CanonicalWeakLiftKernel (κ n))
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (p : E) (pΩ : p ∈ Ω) (pD : ∀ n, p ∈ D n)
    {e : ℕ → ℝ} (eh : Tendsto e atTop (𝓝 0))
    (hfront : ∀ n, ∀ y ∈ frontier (D n), ∃ x ∈ frontier Ω, dist y x ≤ e n)
    (hexh : ∀ x ∈ Ω, ∀ᶠ n in atTop, x ∈ D n)
    {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) (away : p ∉ tsupport f) :
    Tendsto (fun n ↦ ∫ y : frontier (D n), f y ∂κ n ⟨p,pD n⟩) atTop
      (𝓝 (∫ y : frontier Ω, f y ∂η ⟨p,pΩ⟩)) := by
  let g := canonicalGreenCandidate oΩ η ⟨p,pΩ⟩
  let gD (n : ℕ) := canonicalGreenCandidate (oD n) (κ n) ⟨p,pD n⟩
  let B := fun x ↦ ‖Ω.indicator (fun y ↦ g y * Δ f y) x‖
  have hg := continuous_canonicalGreen_indicator_mul_laplacian oΩ bΩ cΩ R0 sub η repη ⟨p,pΩ⟩ fs away
  have hB : Integrable B ℒ := by
    apply hg.1.norm.integrable_of_hasCompactSupport
    apply fc.isCompact.of_isClosed_subset (isClosed_tsupport B)
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    by_contra hn
    have h0 : (Ω.indicator (fun y ↦ g y * Δ f y)) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hn (hg.2 hs))
    exact hx (by simp [B,h0])
  apply canonical_boundary_pairing_limit_of_dominated_Green oD oΩ R0
    (fun n => (hD n).trans sub) sub κ repκ η repη hd
    (fun n => ⟨p,pD n⟩) ⟨p,pΩ⟩ fs fc (fun _ => away) away hB
  · intro n
    exact (continuous_canonicalGreen_indicator_mul_laplacian (oD n) (bΩ.subset (hD n)) (cD n)
      R0 ((hD n).trans sub) (κ n) (repκ n) ⟨p,pD n⟩ fs away).1.aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ D n
      · have hxΩ := hD n hx
        by_cases hxp : x = p
        · have hΔ : Δ f x = 0 := ambient_laplacian_eq_zero_off_tsupport (hxp.symm ▸ away)
          simp [B,hx,hxΩ,hΔ]
        · have hm : gD n x ≤ g x := canonicalGreenCandidate_mono_domain (oD n) oΩ bΩ conΩ (hD n)
            (nD n) (cD n) cΩ R0 sub (κ n) (repκ n) η repη ⟨p,pD n⟩ hd x hx
          have hpos : 0 ≤ gD n x := (canonicalGreenCandidate_positive (oD n) (bΩ.subset (hD n)) (conD n)
            (cD n) R0 ((hD n).trans sub) (κ n) (repκ n) ⟨p,pD n⟩ hd x ⟨hx,hxp⟩).le
          have hnorm : ‖gD n x‖ ≤ ‖g x‖ := by
            rw [Real.norm_of_nonneg hpos,Real.norm_of_nonneg (hpos.trans hm)]
            exact hm
          change ‖(D n).indicator (fun y => gD n y * Δ f y) x‖ ≤ B x
          simp only [B,indicator_of_mem hx,indicator_of_mem hxΩ,norm_mul]
          exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      · simp only [indicator_of_notMem hx,norm_zero,B]
        exact norm_nonneg _
  · refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · have hb : Tendsto (fun n ↦ gD n x) atTop (𝓝 (g x)) := by
        refine Metric.tendsto_nhds.mpr fun a ha => ?_
        have eGap := canonical_Green_eventual_uniform_gap_of_frontier_approximation
          oΩ oD bΩ cΩ cD conΩ hD nD R0 sub hd κ repκ η repη p pΩ pD eh hfront (half_pos ha)
        filter_upwards [eGap,hexh x hx] with n hn hxn
        have h := hn x hxn
        change 0 ≤ g x-gD n x ∧ g x-gD n x ≤ a/2 at h
        rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg h.1]
        linarith [h.2]
      have hp' := hb.mul (tendsto_const_nhds (x := Δ f x))
      rw [indicator_of_mem hx]
      refine hp'.congr' ((hexh x hx).mono (fun n hn => ?_))
      exact (indicator_of_mem hn (fun y : E => gD n y * Δ f y)).symm
    · have hnot (n : ℕ) : x ∉ D n := fun hh => hx (hD n hh)
      simp only [indicator_of_notMem hx,indicator_of_notMem (hnot _)]
      exact tendsto_const_nhds (x := (0:ℝ))

#print axioms canonicalGreenCandidate_zero_trace_within
#print axioms continuous_canonicalGreen_indicator_mul_laplacian
#print axioms canonical_Green_eventual_uniform_gap_of_frontier_approximation
#print axioms canonical_boundary_pairing_limit_of_chart_exhaustion
end
end WassersteinHarmonicMapUniqueness
