import MathProofs.WassersteinExteriorGreenHarmonicComparison
import MathProofs.WassersteinGreenPositive

/-! Monotonicity of the canonical Green function under domain inclusion.
The common fundamental pole cancels before the maximum principle, so
no estimate near the pole is used. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1600000 in
theorem canonicalGreenCandidate_mono_domain {D Ω : Set E} (oD : IsOpen D) (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (conΩ : IsPreconnected Ω) (DΩ : D ⊆ Ω)
    (nD : D ≠ univ) (cD : HasRigidLipschitzBoundaryCharts D) (cΩ : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel D (frontier D)) [IsMarkovKernel κ] (repκ : CanonicalWeakLiftKernel κ)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (p : D) (hd : 2 ≤ d+1) (x : E) (hx : x ∈ D) :
    canonicalGreenCandidate oD κ p x ≤
      canonicalGreenCandidate oΩ η ⟨p,DΩ p.property⟩ x := by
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
  let H (z : E) := HΩ z-HD z
  have e (z : E) : H z = GD z-GΩ z := by
    change HΩ z-HD z =
      (sourceFundamentalPotential (p:E) z-HD z)-(sourceFundamentalPotential (p:E) z-HΩ z)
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
    have nz : ∀ᶠ z in 𝓝[D] y, z ≠ (p:E) :=
      (nhdsWithin_le_nhds (s:=D)) (isClosed_singleton.isOpen_compl.mem_nhds
        (source_pole_ne_boundary oD p ⟨y,hy⟩))
    filter_upwards [self_mem_nhdsWithin,T (Iio_mem_nhds ε0),nz] with z hz zε zp
    have gz : 0 ≤ GΩ z := (canonicalGreenCandidate_positive oΩ bΩ conΩ cΩ R0 sub η repη P hd z
      ⟨DΩ hz,zp⟩).le
    rw [e]
    exact (sub_le_self _ gz).trans zε.le
  have Hh : HarmonicOnNhd H D := by
    have h := (HΩh.mono DΩ).add (HDh.const_smul (c:=(-1:ℝ)))
    have eq : H = HΩ+(-1:ℝ) • HD := by funext z; simp [H,sub_eq_add_neg]
    exact eq.symm ▸ h
  have Hx := smooth_harmonic_nonpositive_of_boundary_limsup oD bD.isCompact_closure
    nD ((HΩs.mono DΩ).sub HDs) Hh byD x hx
  exact sub_nonpos.mp ((e x) ▸ Hx)

#print axioms canonicalGreenCandidate_mono_domain
end
end WassersteinHarmonicMapUniqueness
