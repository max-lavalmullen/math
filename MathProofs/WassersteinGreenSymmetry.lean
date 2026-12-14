import MathProofs.WassersteinRegularizedGreenGraph

/-! Exact reciprocity for distinct Green poles. The proof uses
disjoint smooth radial sources and symmetry of the real Dirichlet
energy pairing; the exterior agreement and radial means are exact,
so no limiting argument is needed. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem canonicalGreenCandidate_radial_mean {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ) (p : Ω) :
    HasInteriorRadialMean (Ω \ {(p:E)}) (canonicalGreenCandidate oΩ κ p) := by
  let F := fundamentalBoundaryData oΩ p
  let v := harmonicBorelExtension κ (⇑F)
  let D := Ω \ {(p:E)}
  have bΩ : Bornology.IsBounded Ω := isBounded_closedBall.subset sub
  have KF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp KF
  have vs : ContDiffOn ℝ ∞ v Ω := harmonicBorelExtension_smooth oΩ hR sub (Nat.succ_pos d)
    κ rep F.continuous.measurable (norm_nonneg F) F.norm_coe_le_norm
  have vh : HarmonicOnNhd v Ω := harmonicBorelExtension_harmonicOnNhd oΩ hR sub (Nat.succ_pos d)
    κ rep F.continuous.measurable (norm_nonneg F) F.norm_coe_le_norm
  have Ps : ContDiffOn ℝ ∞ (sourceFundamentalPotential (p:E)) D :=
    fun x hx ↦ (sourceFundamentalPotential_contDiffAt (show x ≠ (p:E) from hx.2)).contDiffWithinAt
  have Ph : HarmonicOnNhd (sourceFundamentalPotential (p:E)) D :=
    fun x hx ↦ sourceFundamentalPotential_harmonicAt (show x ≠ (p:E) from hx.2)
  apply smooth_harmonic_hasInteriorRadialMean (oΩ.sdiff isClosed_singleton)
    (Ps.sub (vs.mono diff_subset))
  have J := Ph.add ((vh.mono (diff_subset (t:={(p:E)}))).const_smul (c:=(-1:ℝ)))
  have eq : canonicalGreenCandidate oΩ κ p = sourceFundamentalPotential (p:E) + (-1:ℝ) • v := by
    funext x
    change sourceFundamentalPotential (p:E) x-v x = sourceFundamentalPotential (p:E) x+(-1)*v x
    ring
  change HarmonicOnNhd (canonicalGreenCandidate oΩ κ p) D
  exact eq.symm ▸ J

theorem canonicalRegularizedGreen_pairing_at_separated_center {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (p q : Ω) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (rball : closedBall (p:E) (2*r) ⊆ Ω \ {(q:E)})
    (sep : r+s < dist (p:E) q)
    (b : zeroDirichletGraph Ω)
    (be : (⇑b.val.1) =ᵐ[(ℒ).restrict Ω] canonicalRegularizedGreen oΩ κ q s) :
    (∫ x : E, normalizedRadialDensity (p:E) r x*b.val.1 x ∂ℒ) =
      canonicalGreenCandidate oΩ κ q (p:E) := by
  have S : closedBall (p:E) r ⊆ closedBall (p:E) (2*r) :=
    closedBall_subset_closedBall (by linarith)
  have po : (p:E) ∈ Ω \ {(q:E)} := rball (mem_closedBall_self (by positivity))
  have mean := canonicalGreenCandidate_radial_mean oΩ hR sub κ rep q (p:E) po r (2*r) hr
    (by linarith) rball
  have eq : ∀ᵐ x ∂ℒ, x ∈ Ω → b.val.1 x = canonicalRegularizedGreen oΩ κ q s x :=
    (ae_restrict_iff' oΩ.measurableSet).mp be
  rw [mean]
  unfold normalizedRadialAverage
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  by_cases H : x ∈ closedBall (p:E) r
  · have R : dist x (p:E) ≤ r := H
    have far : s < dist x (q:E) := by
      linarith [dist_triangle (p:E) x (q:E),dist_comm x (p:E)]
    rw [hx (rball (S H)).1,canonicalRegularizedGreen_agrees oΩ κ q hs far]
  · have Z : normalizedRadialDensity (p:E) r x = 0 := by
      by_contra hs'
      exact H (normalizedRadialDensity_support hr _ hs')
    simp [Z]

set_option maxHeartbeats 1500000 in
theorem canonicalGreenCandidate_symmetric {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p q : Ω) :
    canonicalGreenCandidate oΩ κ p (q:E) = canonicalGreenCandidate oΩ κ q (p:E) := by
  by_cases pe : (p:E) = (q:E)
  · have eq : p = q := Subtype.ext pe
    subst q
    rfl
  obtain ⟨a,ap,aΩ⟩ := isOpen_iff.mp oΩ (p:E) p.property
  obtain ⟨b,bp,bΩ⟩ := isOpen_iff.mp oΩ (q:E) q.property
  have hD : 0 < dist (p:E) q := dist_pos.mpr pe
  let r := min a (min b (dist (p:E) q))/8
  have rp : 0 < r := div_pos (lt_min ap (lt_min bp hD)) (by norm_num)
  have ra : 2*r < a := by dsimp [r]; linarith [min_le_left a (min b (dist (p:E) q))]
  have rb : 2*r < b := by
    have h := (min_le_right a (min b (dist (p:E) q))).trans (min_le_left b (dist (p:E) q))
    dsimp [r]; linarith
  have rd : r+r < dist (p:E) q := by
    have h := (min_le_right a (min b (dist (p:E) q))).trans (min_le_right b (dist (p:E) q))
    dsimp [r]; linarith
  have pball : closedBall (p:E) (2*r) ⊆ Ω \ {(q:E)} := by
    intro z hz
    refine ⟨aΩ (closedBall_subset_ball ra hz),?_⟩
    intro e
    have he : z = (q:E) := e
    subst z
    have h : dist (q:E) p ≤ 2*r := hz
    linarith [dist_comm (q:E) (p:E)]
  have qball : closedBall (q:E) (2*r) ⊆ Ω \ {(p:E)} := by
    intro z hz
    refine ⟨bΩ (closedBall_subset_ball rb hz),?_⟩
    intro e
    have he : z = (p:E) := e
    subst z
    have h : dist (p:E) q ≤ 2*r := hz
    linarith
  have sr : r ≤ 2*r := by linarith
  obtain ⟨g,gv,gform⟩ := canonicalRegularizedGreen_zeroDirichletGraph oΩ hR sub κ rep hd p rp
    ((closedBall_subset_closedBall sr).trans (pball.trans diff_subset))
  obtain ⟨h,hv,hform⟩ := canonicalRegularizedGreen_zeroDirichletGraph oΩ hR sub κ rep hd q rp
    ((closedBall_subset_closedBall sr).trans (qball.trans diff_subset))
  have pval := canonicalRegularizedGreen_pairing_at_separated_center oΩ hR sub κ rep p q rp rp pball rd h hv
  have qval := canonicalRegularizedGreen_pairing_at_separated_center oΩ hR sub κ rep q p rp rp qball
    (by rwa [dist_comm]) g gv
  have flip : inner ℝ g.val.2 h.val.2 = inner ℝ h.val.2 g.val.2 := real_inner_comm _ _
  have eq := (gform h).symm.trans (flip.trans (hform g))
  rw [pval,qval] at eq
  exact (mul_left_cancel₀ (fundamentalFluxConstant_pos hd).ne' eq).symm

#print axioms canonicalGreenCandidate_radial_mean
#print axioms canonicalGreenCandidate_symmetric
end
end WassersteinHarmonicMapUniqueness
