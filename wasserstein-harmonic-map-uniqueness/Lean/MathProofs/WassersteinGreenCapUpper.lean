import MathProofs.WassersteinGreenCandidate
import MathProofs.WassersteinBoundaryLimsupMaximum

/-! One exterior comparison of the Green candidate with a larger
boundary cap, in dimension at least three. This is an upper bound;
it does not assert Green symmetry, a CFMS lower bound, boundary
Harnack or change of pole. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem sourceFundamentalPotential_newtonian_norm {z x : E} (hd : 2 < d+1) :
    sourceFundamentalPotential z x = ‖x-z‖^(2-((d+1:ℕ):ℝ)) := by
  rw [sourceFundamentalPotential,fundamentalRadialProfile,if_neg (ne_of_gt hd)]
  rw [← Real.rpow_natCast ‖x-z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

theorem canonicalGreenCandidate_le_newtonian {Ω : Set E} (oΩ : IsOpen Ω)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (p x : Ω)
    (hd : 2 < d+1) :
    canonicalGreenCandidate oΩ κ p (x:E) ≤ ‖(x:E)-p‖^(2-((d+1:ℕ):ℝ)) := by
  unfold canonicalGreenCandidate
  rw [sourceFundamentalPotential_newtonian_norm hd]
  apply sub_le_self
  have v : harmonicBorelExtension κ (⇑(fundamentalBoundaryData oΩ p)) (x:E) =
      ∫ y, fundamentalBoundaryData oΩ p y ∂κ x := dif_pos x.property
  rw [v]
  apply integral_nonneg
  intro y
  change 0 ≤ sourceFundamentalPotential (p:E) (y:E)
  rw [sourceFundamentalPotential_newtonian_norm hd]
  exact Real.rpow_nonneg (norm_nonneg _) _

set_option maxHeartbeats 2100000 in
theorem canonicalGreenCandidate_exterior_cap_upper_of_bound {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    {ρ r U0 : ℝ} (hρ : ρ < 1) (hr : 0 < r) (hU : 0 ≤ U0) {y : E}
    (p : Ω) (py : dist (p:E) y ≤ r/2)
    (nearTail : ∀ z : Ω, dist (z:E) y < 2*r →
      (ambientHarmonicFiber κ z).real (closedBall y (32*r))ᶜ ≤ ρ)
    (extBound : ∀ z : Ω, r < dist (z:E) y → canonicalGreenCandidate oΩ κ p (z:E) ≤ U0)
    (x : Ω) (xy : r < dist (x:E) y) :
    canonicalGreenCandidate oΩ κ p (x:E) ≤
      ((1-ρ)⁻¹*U0)*(ambientHarmonicFiber κ x).real (closedBall y (32*r)) := by
  classical
  let D := Ω \ closedBall y r
  let cap := closedBall y (32*r)
  let J := (Subtype.val : frontier Ω → E) ⁻¹' cap
  let f := J.indicator (fun _ : frontier Ω ↦ (1:ℝ))
  let w := harmonicBorelExtension κ f
  let G := canonicalGreenCandidate oΩ κ p
  let M := (1-ρ)⁻¹*U0
  let u (z : E) := G z-M*w z
  have oD : IsOpen D := oΩ.sdiff isClosed_closedBall
  have DD : D ⊆ Ω := diff_subset
  have notp : (p:E) ∉ D := fun h ↦ h.2 (show dist (p:E) y ≤ r from by linarith [hr])
  have dsub : D ⊆ Ω \ {(p:E)} := by
    intro z hz
    exact ⟨hz.1,fun h ↦ notp ((mem_singleton_iff.mp h) ▸ hz)⟩
  have hM : 0 ≤ M := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hρ.le)) hU
  have Jm : MeasurableSet J := measurable_subtype_coe isClosed_closedBall.measurableSet
  have fm : Measurable f := measurable_const.indicator Jm
  have fb (z : frontier Ω) : ‖f z‖ ≤ 1 := by
    by_cases h : z ∈ J <;> simp [f,h]
  have wmass (z : Ω) : w z = (ambientHarmonicFiber κ z).real cap := by
    have ew : w z = ∫ q, f q ∂κ z := dif_pos z.property
    rw [ew]
    change (∫ q, J.indicator 1 q ∂κ z) = _
    rw [integral_indicator_one Jm]
    unfold Measure.real ambientHarmonicFiber
    rw [Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet]
  have w0 (z : Ω) : 0 ≤ w z := by rw [wmass]; exact ENNReal.toReal_nonneg
  have ws : ContDiffOn ℝ ∞ w Ω :=
    harmonicBorelExtension_smooth oΩ hR sub (Nat.succ_pos d) κ rep fm zero_le_one fb
  have wh : HarmonicOnNhd w Ω :=
    harmonicBorelExtension_harmonicOnNhd oΩ hR sub (Nat.succ_pos d) κ rep fm zero_le_one fb
  have KF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp KF
  let F := fundamentalBoundaryData oΩ p
  have Vs := harmonicBorelExtension_smooth oΩ hR sub (Nat.succ_pos d) κ rep
    F.continuous.measurable (norm_nonneg F) F.norm_coe_le_norm
  have Gs : ContDiffOn ℝ ∞ G D := by
    apply ContDiffOn.sub _ (Vs.mono DD)
    intro z hz
    exact (sourceFundamentalPotential_contDiffAt (show z ≠ (p:E) from (dsub hz).2)).contDiffWithinAt
  obtain ⟨Gh,Gb,_⟩ := canonicalGreenCandidate_dirichlet_properties oΩ bΩ ch hR sub κ rep p
  have U : HarmonicOnNhd u D := by
    have J := (Gh.mono dsub).add ((wh.mono DD).const_smul (c:=-M))
    have He : u = G + (-M) • w := by funext z; change G z-M*w z = G z+(-M)*w z; ring
    exact He.symm ▸ J
  have Hu : ContDiffOn ℝ ∞ u D := Gs.sub (contDiffOn_const.mul (ws.mono DD))
  have near (z : Ω) (hz : dist (z:E) y < 2*r) : 1-ρ ≤ w z := by
    have far := nearTail z hz
    let μ := ambientHarmonicFiber κ z
    letI : IsProbabilityMeasure μ := ambientHarmonicFiber_probability κ z
    change μ.real capᶜ ≤ ρ at far
    rw [wmass]
    change 1-ρ ≤ μ.real cap
    rwa [measureReal_compl isClosed_closedBall.measurableSet,measureReal_def,measure_univ,
      ENNReal.toReal_one,sub_le_comm] at far
  have bdy (b : E) (hb : b ∈ frontier D) (ε : ℝ) (εp : 0 < ε) :
      ∀ᶠ z in 𝓝[D] b, u z ≤ ε := by
    have bcl : b ∈ closure D := frontier_subset_closure hb
    have bcΩ : b ∈ closure Ω := closure_mono DD bcl
    by_cases bo : b ∈ Ω
    · have NC : b ∉ D := by
        have h := hb
        rw [frontier,oD.interior_eq] at h
        exact h.2
      have lb : r ≤ dist b y := by
        apply closure_minimal _ (isClosed_le continuous_const (continuous_id.dist continuous_const)) bcl
        intro z hz
        exact (lt_of_not_ge (show ¬ dist z y ≤ r from hz.2)).le
      have ub : dist b y ≤ r := by by_contra! h; exact NC ⟨bo,not_le.mpr h⟩
      have sh : dist b y < 2*r := by linarith [hr]
      have N : {z : E | dist z y < 2*r} ∈ 𝓝[D] b :=
        nhdsWithin_le_nhds ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds sh)
      filter_upwards [self_mem_nhdsWithin,N] with z hz hn
      let q : Ω := ⟨z,hz.1⟩
      have lower := mul_le_mul_of_nonneg_left (near q hn) hM
      have eq : M*(1-ρ) = U0 := by
        dsimp [M]
        field_simp [(sub_pos.mpr hρ).ne']
      rw [eq] at lower
      have H := (extBound q (lt_of_not_ge (show ¬ dist z y ≤ r from hz.2))).trans lower
      exact (sub_nonpos.mpr H).trans εp.le
    · have bB : b ∈ frontier Ω := by rw [frontier,oΩ.interior_eq]; exact ⟨bcΩ,bo⟩
      let a (z : E) : Ω := if hz : z ∈ Ω then ⟨z,hz⟩ else p
      have eq : (fun z ↦ (a z:E)) =ᶠ[𝓝[D] b] fun z ↦ z := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [a,DD hz]
      have T : Tendsto (fun z : E ↦ z) (𝓝[D] b) (𝓝 b) := nhdsWithin_le_nhds
      have gl := Gb ⟨b,bB⟩ a (T.congr' eq.symm)
      have Lim : Tendsto G (𝓝[D] b) (𝓝 0) :=
        gl.congr' (eq.mono fun z hz ↦ congrArg G hz)
      filter_upwards [self_mem_nhdsWithin,Lim (Iio_mem_nhds εp)] with z hz gz
      have wnon := w0 ⟨z,hz.1⟩
      exact (sub_le_self _ (mul_nonneg hM wnon)).trans (show G z ≤ ε from gz.le)
  have bD : IsCompact (closure D) := (bΩ.subset DD).isCompact_closure
  have ud := smooth_harmonic_nonpositive_of_boundary_limsup oD bD
    (fun top ↦ notp (top ▸ mem_univ _)) Hu U bdy (x:E) ⟨x.property,not_le.mpr xy⟩
  change G x - M*w x ≤ 0 at ud
  rw [wmass] at ud
  exact sub_nonpos.mp ud

set_option maxHeartbeats 1300000 in
theorem canonicalGreenCandidate_exterior_cap_upper {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 < d+1) :
    ∃ A > (0:ℝ), ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
        ∀ p x : Ω, dist (p:E) y ≤ r/2 → r < dist (x:E) y →
        canonicalGreenCandidate oΩ κ p (x:E) ≤
          (A*(r/2)^(2-((d+1:ℕ):ℝ)))*(ambientHarmonicFiber κ x).real (closedBall y (32*r)) := by
  obtain ⟨ρ,hρ,r₀,r₀0,decay⟩ := canonical_rigid_exterior_geometric_decay oΩ bΩ ch hR sub κ rep
  refine ⟨(1-ρ)⁻¹,inv_pos.mpr (sub_pos.mpr hρ.2),r₀/32,by positivity,?_⟩
  intro y hy r hr p x py xy
  apply canonicalGreenCandidate_exterior_cap_upper_of_bound oΩ bΩ ch hR sub κ rep hρ.2 hr.1
    (Real.rpow_nonneg (half_pos hr.1).le _) p py _ _ x xy
  · intro z hz
    have nt : dist (z:E) y ≤ (32*r)/(2*8^1) := by norm_num; linarith
    simpa only [pow_one] using decay y hy (32*r) ⟨by linarith [hr.1],by linarith [hr.2]⟩ 1 z nt
  · intro z hz
    have B := canonicalGreenCandidate_le_newtonian oΩ κ p z hd
    have N : r/2 ≤ ‖(z:E)-p‖ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle (z:E) (p:E) y]
    have hdim : (2:ℝ) < ((d+1:ℕ):ℝ) := by exact_mod_cast hd
    exact B.trans (Real.rpow_le_rpow_of_exponent_nonpos (half_pos hr.1) N (by linarith))

#print axioms canonicalGreenCandidate_exterior_cap_upper_of_bound
#print axioms canonicalGreenCandidate_exterior_cap_upper
end
end WassersteinHarmonicMapUniqueness
