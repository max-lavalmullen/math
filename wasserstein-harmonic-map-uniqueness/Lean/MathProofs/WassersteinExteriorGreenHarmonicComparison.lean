import MathProofs.WassersteinBoundaryLimsupMaximum
import MathProofs.WassersteinGreenCandidate

/-! Compare a Green function to a nonnegative harmonic function outside
an interior sphere. The real boundary may be disconnected and the
harmonic comparator need not be continuous on it. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1500000 in
theorem canonicalGreenCandidate_compare_outside_interior_sphere {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (a : Ω) {s t M : ℝ} (s0 : 0 < s) (t0 : 0 ≤ t) (M0 : 0 ≤ M)
    {u : E → ℝ} (us : ContDiffOn ℝ ∞ u Ω) (uh : HarmonicOnNhd u Ω)
    (u0 : ∀ x ∈ Ω, 0 ≤ u x)
    (sphere : ∀ x ∈ Ω, dist x (a:E) = s → t*canonicalGreenCandidate oΩ κ a x ≤ M*u x)
    (p : Ω) (ext : s < dist (p:E) a) :
    t*canonicalGreenCandidate oΩ κ a (p:E) ≤ M*u p := by
  classical
  let D := Ω \ closedBall (a:E) s
  let G := canonicalGreenCandidate oΩ κ a
  let v (x : E) := t*G x-M*u x
  have oD : IsOpen D := oΩ.sdiff isClosed_closedBall
  have sΩ : D ⊆ Ω := diff_subset
  have ap : (a:E) ∉ D := fun hx ↦ hx.2 (mem_closedBall_self s0.le)
  have sa : D ⊆ Ω \ {(a:E)} := fun x hx ↦ ⟨hx.1,fun h ↦ ap ((mem_singleton_iff.mp h) ▸ hx)⟩
  have KF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp KF
  let F := fundamentalBoundaryData oΩ a
  let Z := harmonicBorelExtension κ (⇑F)
  have Zs : ContDiffOn ℝ ∞ Z Ω := harmonicBorelExtension_smooth oΩ hR sub (Nat.succ_pos d)
    κ rep F.continuous.measurable (norm_nonneg F) F.norm_coe_le_norm
  have Gs : ContDiffOn ℝ ∞ G (Ω \ {(a:E)}) :=
    (show ContDiffOn ℝ ∞ (sourceFundamentalPotential (a:E)) (Ω \ {(a:E)}) from
      fun x hx ↦ (sourceFundamentalPotential_contDiffAt (show x ≠ (a:E) from hx.2)).contDiffWithinAt)
      |>.sub (Zs.mono diff_subset)
  obtain ⟨Gh,Gb,_⟩ := canonicalGreenCandidate_dirichlet_properties oΩ bΩ ch hR sub κ rep a
  have vs : ContDiffOn ℝ ∞ v D :=
    (contDiffOn_const.mul (Gs.mono sa)).sub (contDiffOn_const.mul (us.mono sΩ))
  have vh : HarmonicOnNhd v D := by
    have J := ((Gh.mono sa).const_smul (c:=t)).add ((uh.mono sΩ).const_smul (c:=-M))
    have e : v = t • G+(-M) • u := by funext x; change t*G x-M*u x = t*G x+(-M)*u x; ring
    exact e.symm ▸ J
  have bdy (x : E) (hx : x ∈ frontier D) (ε : ℝ) (ε0 : 0 < ε) :
      ∀ᶠ z in 𝓝[D] x, v z ≤ ε := by
    have xc : x ∈ closure D := frontier_subset_closure hx
    have xΩc : x ∈ closure Ω := closure_mono sΩ xc
    by_cases h : x ∈ Ω
    · have lo : s ≤ dist x (a:E) := by
        apply closure_minimal _ (isClosed_le continuous_const (continuous_id.dist continuous_const)) xc
        exact fun y hy ↦ (lt_of_not_ge (show ¬dist y (a:E) ≤ s from hy.2)).le
      have hi : dist x (a:E) ≤ s := by
        by_contra! hh
        exact (oD.frontier_eq.le hx).2 ⟨h,not_le.mpr hh⟩
      have xN : x ∈ Ω \ {(a:E)} := ⟨h,fun h' ↦ by
        have eq : x = (a:E) := h'
        rw [eq,dist_self] at lo
        exact s0.not_ge lo⟩
      have sm := (oΩ.sdiff isClosed_singleton).mem_nhds xN
      have vc : ContinuousAt v x :=
        (continuousAt_const.mul ((Gs x xN).continuousWithinAt.continuousAt sm)).sub
          (continuousAt_const.mul ((us x h).continuousWithinAt.continuousAt (oΩ.mem_nhds h)))
      have v0 : v x ≤ 0 := sub_nonpos.mpr (sphere x h (le_antisymm hi lo))
      have ev : ∀ᶠ z in 𝓝 x, v z < ε := vc (Iio_mem_nhds (v0.trans_lt ε0))
      exact (ev.filter_mono nhdsWithin_le_nhds).mono fun _ h' ↦ h'.le
    · have xb : x ∈ frontier Ω := oΩ.frontier_eq.ge ⟨xΩc,h⟩
      let b (z : E) : Ω := if hz : z ∈ Ω then ⟨z,hz⟩ else a
      have e : (fun z ↦ (b z:E)) =ᶠ[𝓝[D] x] fun z ↦ z := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [b,sΩ hz]
      have tend : Tendsto (fun z : E ↦ z) (𝓝[D] x) (𝓝 x) := nhdsWithin_le_nhds
      have T : Tendsto G (𝓝[D] x) (𝓝 0) :=
        (Gb ⟨x,xb⟩ b (tend.congr' e.symm)).congr' (e.mono fun z hz ↦ congrArg G hz)
      have te : Tendsto (fun z ↦ t*G z) (𝓝[D] x) (𝓝 (0:ℝ)) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul T
      have ev : ∀ᶠ z in 𝓝[D] x, t*G z < ε := te (Iio_mem_nhds ε0)
      filter_upwards [ev,self_mem_nhdsWithin] with z hz zd
      have H0 : 0 ≤ M*u z := mul_nonneg M0 (u0 z (sΩ zd))
      exact (sub_le_self _ H0).trans hz.le
  have H := smooth_harmonic_nonpositive_of_boundary_limsup oD
    (bΩ.subset sΩ).isCompact_closure (fun e ↦ ap (e ▸ mem_univ _)) vs vh bdy
    (p:E) ⟨p.property,not_le.mpr ext⟩
  exact sub_nonpos.mp H

#print axioms canonicalGreenCandidate_compare_outside_interior_sphere
end
end WassersteinHarmonicMapUniqueness
