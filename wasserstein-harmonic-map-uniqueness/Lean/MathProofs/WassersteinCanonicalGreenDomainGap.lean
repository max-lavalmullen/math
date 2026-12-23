import MathProofs.WassersteinCanonicalGreenDomainMonotone

/-! A Green difference on an interior approximant inherits a uniform
bound on that approximant’s boundary. This separates the analytic
convergence from the remaining chart-patching construction. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1600000 in
theorem canonicalGreenCandidate_gap_le_boundary_limsup {D Ω : Set E} (oD : IsOpen D) (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (DΩ : D ⊆ Ω)
    (nD : D ≠ univ) (cD : HasRigidLipschitzBoundaryCharts D) (cΩ : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel D (frontier D)) [IsMarkovKernel κ] (repκ : CanonicalWeakLiftKernel κ)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (p : D) (A : ℝ)
    (boundary : ∀ y ∈ frontier D, ∀ ε > (0:ℝ), ∀ᶠ z in 𝓝[D] y,
      canonicalGreenCandidate oΩ η ⟨p,DΩ p.property⟩ z ≤ A+ε)
    (x : E) (hx : x ∈ D) :
    canonicalGreenCandidate oΩ η ⟨p,DΩ p.property⟩ x -
      canonicalGreenCandidate oD κ p x ≤ A := by
  classical
  let P : Ω := ⟨p,DΩ p.property⟩
  let bD := bΩ.subset DΩ
  letI : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bD.closure.subset frontier_subset_closure))
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure))
  let FD := fundamentalBoundaryData oD p
  let FΩ := fundamentalBoundaryData oΩ P
  let HD := harmonicBorelExtension κ (⇑FD)
  let HΩ := harmonicBorelExtension η (⇑FΩ)
  let GD := canonicalGreenCandidate oD κ p
  let GΩ := canonicalGreenCandidate oΩ η P
  let H (z : E) := HD z-HΩ z-A
  have e (z : E) : H z = GΩ z-GD z-A := by
    change HD z-HΩ z-A =
      (sourceFundamentalPotential (p:E) z-HΩ z)-(sourceFundamentalPotential (p:E) z-HD z)-A
    ring
  have HDs : ContDiffOn ℝ ∞ HD D := harmonicBorelExtension_smooth oD R0 (DΩ.trans sub)
    (Nat.succ_pos d) κ repκ FD.continuous.measurable (norm_nonneg FD) FD.norm_coe_le_norm
  have HΩs : ContDiffOn ℝ ∞ HΩ Ω := harmonicBorelExtension_smooth oΩ R0 sub
    (Nat.succ_pos d) η repη FΩ.continuous.measurable (norm_nonneg FΩ) FΩ.norm_coe_le_norm
  have HDh : HarmonicOnNhd HD D :=
    (canonical_rigid_classical_continuous_dirichlet.{0} oD bD cD R0 (DΩ.trans sub) κ repκ FD).1
  have HΩh : HarmonicOnNhd HΩ Ω :=
    (canonical_rigid_classical_continuous_dirichlet.{0} oΩ bΩ cΩ R0 sub η repη FΩ).1
  obtain ⟨_,GDby,_⟩ := canonicalGreenCandidate_dirichlet_properties.{0} oD bD cD R0 (DΩ.trans sub) κ repκ p
  have byD (y : E) (hy : y ∈ frontier D) (ε : ℝ) (ε0 : 0 < ε) :
      ∀ᶠ z in 𝓝[D] y, H z ≤ ε := by
    let q (z : E) : D := if hz : z ∈ D then ⟨z,hz⟩ else p
    have eq : (fun z ↦ (q z:E)) =ᶠ[𝓝[D] y] fun z ↦ z :=
      (show ∀ᶠ z in 𝓝[D] y, z ∈ D from self_mem_nhdsWithin).mono (fun z hz ↦ by simp [q,hz])
    have idT : Tendsto (fun z : E ↦ z) (𝓝[D] y) (𝓝 y) := nhdsWithin_le_nhds
    have T : Tendsto GD (𝓝[D] y) (𝓝 0) :=
      (GDby ⟨y,hy⟩ q (idT.congr' eq.symm)).congr'
        (eq.mono fun z hz ↦ congrArg GD hz)
    have hb := boundary y hy (ε/2) (half_pos ε0)
    have ev : ∀ᶠ z in 𝓝[D] y, -(ε/2) < GD z := T (Ioi_mem_nhds (by linarith))
    filter_upwards [ev,hb] with z zε zA
    rw [e]
    change GΩ z ≤ A + ε/2 at zA
    linarith only [zε,zA]
  have Hh : HarmonicOnNhd H D := by
    have h := (HDh.add ((HΩh.mono DΩ).const_smul (c:=(-1:ℝ)))).add
      (show HarmonicOnNhd (fun _ : E ↦ -A) D from fun z _ ↦ ⟨contDiffAt_const,Eventually.of_forall (fun y ↦ by
        change Δ (fun _ : E ↦ -A) y = 0
        rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]; simp [iteratedFDeriv_two_apply,fderiv_const])⟩)
    have eq : H = HD+(-1:ℝ) • HΩ+(fun _ : E ↦ -A) := by
      funext z
      change HD z-HΩ z-A = HD z+(-1)*HΩ z+ -A
      ring
    exact eq.symm ▸ h
  have Hx := smooth_harmonic_nonpositive_of_boundary_limsup oD bD.isCompact_closure
    nD ((HDs.sub (HΩs.mono DΩ)).sub contDiffOn_const) Hh byD x hx
  exact sub_nonpos.mp ((e x) ▸ Hx)

#print axioms canonicalGreenCandidate_gap_le_boundary_limsup
end
end WassersteinHarmonicMapUniqueness
