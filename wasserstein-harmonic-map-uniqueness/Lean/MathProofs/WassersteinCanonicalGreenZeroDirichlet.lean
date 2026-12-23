import MathProofs.WassersteinRegularizedGreenGraph
import MathProofs.WassersteinLocalClassicalGradient

/-! The canonical Green function is locally represented at the boundary by an actual
    zero-Dirichlet Sobolev graph element. Cut off the fundamental singularity inside the
    domain and use the defining variational representation of the same harmonic kernel. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 2000000 in
theorem canonicalGreenCandidate_boundary_zeroDirichlet_gradient
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω)
    {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω) :
    ∃ c : zeroDirichletGraph Ω,
      canonicalGreenCandidate oΩ κ p =ᵐ[(ℒ).restrict (Ω \ closedBall (p:E) s)] (⇑c.val.1) ∧
      gradient (canonicalGreenCandidate oΩ κ p) =ᵐ[(ℒ).restrict (Ω \ closedBall (p:E) s)] (⇑c.val.2) ∧
      ∀ t : zeroDirichletGraph Ω, (⇑t.val.1) =ᵐ[(ℒ).restrict (closedBall (p:E) s)] 0 →
        inner ℝ c.val.2 t.val.2 = 0 := by
  obtain ⟨c,hc,hweak⟩ := canonicalRegularizedGreen_zeroDirichletGraph oΩ R0 sub κ rep hd p s0 inside
  let V := Ω \ closedBall (p:E) s
  have hcv : (⇑c.val.1) =ᵐ[(ℒ).restrict V] canonicalRegularizedGreen oΩ κ p s :=
    ae_mono (Measure.restrict_mono_set _ diff_subset) hc
  have hg : canonicalGreenCandidate oΩ κ p =ᵐ[(ℒ).restrict V] (⇑c.val.1) := by
    filter_upwards [hcv,ae_restrict_mem (oΩ.measurableSet.diff isClosed_closedBall.measurableSet)] with x hx hxV
    exact (canonicalRegularizedGreen_agrees oΩ κ p s0 (lt_of_not_ge hxV.2)).symm.trans hx.symm
  refine ⟨c,hg,?_,?_⟩
  · let U := Ω \ closedBall (p:E) s
    have oU : IsOpen U := oΩ.sdiff isClosed_closedBall
    let u := canonicalGreenCandidate oΩ κ p
    have ud : ContDiffOn ℝ 1 u U := by
      intro x hx
      have G : ContDiffAt ℝ ∞ u x := by
        change ContDiffAt ℝ ∞ (fun y ↦ sourceFundamentalPotential (p:E) y -
            harmonicBorelExtension κ (⇑(fundamentalBoundaryData oΩ p)) y) x
        have hx' : x ≠ (p:E) := fun he => hx.2 (he.symm ▸ mem_closedBall_self s0.le)
        have cont := (sourceFundamentalPotential_contDiffAt hx')
        letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp
          (bΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
        let r := fundamentalBoundaryData oΩ p
        exact cont.sub ((harmonicBorelExtension_smooth oΩ R0 sub (Nat.succ_pos d) κ rep
          r.continuous.measurable (norm_nonneg r) r.norm_coe_le_norm) x hx.1
            |>.contDiffAt (oΩ.mem_nhds hx.1))
      exact ((contDiffAt_infty.mp G) 1).contDiffWithinAt
    have Z (i : Fin (d+1)) :
        (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1)) =ᵐ[(ℒ).restrict U]
          directionGrad (⇑c.val.2) (EuclideanSpace.single i 1) := by
      let v : E := EuclideanSpace.single i 1
      have g := (Lp.memLp c.val.2).inner_const (𝕜:=ℝ) v
      have weak : weakDirectionalDerivative ℒ U v (⇑c.val.1) (directionGrad (⇑c.val.2) v) := by
        intro ψ ps pc _
        exact dirichletGraph_actual_weak_gradient c v ψ ps pc (subset_univ _)
      exact weakDirectionalDerivative_eq_local_classical oU ud hg (g.locallyIntegrable (by norm_num)) v weak
    filter_upwards [ae_all_iff.mpr Z] with x hx
    ext i
    have eq := hx i
    change fderiv ℝ u x (EuclideanSpace.single i 1) =
      inner ℝ (c.val.2 x) (EuclideanSpace.single i 1) at eq
    rw [← gradient_inner_eq_fderiv,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right] at eq
    simpa using eq
  · intro t ht
    rw [hweak t]
    have hh := (ae_restrict_iff' (μ := ℒ) (p := fun x => t.val.1 x = 0)
      isClosed_closedBall.measurableSet).mp ht
    have hz : ∀ᵐ x ∂ℒ, normalizedRadialDensity (p:E) s x * t.val.1 x = 0 := by
      filter_upwards [hh] with x hx
      by_cases he : x ∈ closedBall (p:E) s
      · rw [hx he,mul_zero]
      · have he' : normalizedRadialDensity (p:E) s x = 0 := by
          by_contra h
          exact he (normalizedRadialDensity_support s0 (p:E) h)
        rw [he',zero_mul]
    simp [integral_congr_ae hz]

#print axioms canonicalGreenCandidate_boundary_zeroDirichlet_gradient
end
end WassersteinHarmonicMapUniqueness
