import MathProofs.WassersteinGreenCandidate
import MathProofs.WassersteinPuncturedDirichletPositive

/-! Strict positivity of the actual Dirichlet Green candidate with an
unnormalized fundamental pole. No connectedness of a punctured
neighborhood is assumed. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1500000 in
theorem canonicalGreenCandidate_positive {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (con : IsPreconnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ) (p : Ω)
    (hd : 2 ≤ d+1) :
    ∀ x ∈ Ω \ {(p:E)}, 0 < canonicalGreenCandidate oΩ κ p x := by
  classical
  let D : Set E := Ω \ {(p:E)}
  let f := fundamentalBoundaryData oΩ p
  let v := harmonicBorelExtension κ (⇑f)
  let G := canonicalGreenCandidate oΩ κ p
  have cmp : IsCompact (closure Ω) := bΩ.isCompact_closure
  have KF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp KF
  have vs : ContDiffOn ℝ ∞ v Ω := harmonicBorelExtension_smooth oΩ R0 sub (Nat.succ_pos d)
    κ rep f.continuous.measurable (norm_nonneg f) f.norm_coe_le_norm
  have Fs : ContDiffOn ℝ ∞ (sourceFundamentalPotential (p:E)) D :=
    fun x hx ↦ (sourceFundamentalPotential_contDiffAt (show x ≠ (p:E) from hx.2)).contDiffWithinAt
  have Gs : ContDiffOn ℝ ∞ G D := Fs.sub (vs.mono diff_subset)
  obtain ⟨Gh,Gbd,Gp⟩ := canonicalGreenCandidate_dirichlet_properties oΩ bΩ ch R0 sub κ rep p
  refine smooth_punctured_dirichlet_positive oΩ con cmp p.property Gs Gh ?_ ?_
  · intro y hy
    let a (x : E) : Ω := if hx : x ∈ Ω then ⟨x,hx⟩ else p
    have e : (fun x ↦ (a x:E)) =ᶠ[𝓝[D] y] (fun x ↦ x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h : x ∈ Ω := hx.1
      simp [a,h]
    have t0 : Tendsto (fun x : E ↦ x) (𝓝[D] y) (𝓝 y) := nhdsWithin_le_nhds
    have t := Gbd ⟨y,hy⟩ a (t0.congr' e.symm)
    exact t.congr' (e.mono fun x hx ↦ congrArg G hx)
  · exact (Gp hd).mono_left (nhdsWithin_mono _ (diff_subset_compl Ω {(p:E)}))

#print axioms canonicalGreenCandidate_positive
end
end WassersteinHarmonicMapUniqueness
