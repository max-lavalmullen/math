import MathProofs.WassersteinRigidHarmonicCovariance
import MathProofs.WassersteinGreenCandidate
import MathProofs.WassersteinCanonicalPoissonRep
import MathProofs.WassersteinCanonicalLipschitzDirac
import MathProofs.WassersteinBoundaryLimsupMaximum

/-! The two canonical weak kernels need not be definitionally related.
Their classical Dirichlet extensions coincide under a rigid motion by
uniqueness, from which the Green covariance follows. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1900000 in
theorem canonical_dirichlet_rigid_covariance
    (T : E ≃ₗᵢ[ℝ] E) (a : E) {D Ω : Set E}
    (pre : (sobRigidHomeomorph T a) ⁻¹' Ω = D)
    (oD : IsOpen D) (bD : Bornology.IsBounded D) (chD : HasRigidLipschitzBoundaryCharts D)
    (nD : D ≠ univ)
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (chΩ : HasRigidLipschitzBoundaryCharts Ω)
    {R S : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S)
    (subD : D ⊆ closedBall 0 R) (subΩ : Ω ⊆ closedBall 0 S)
    (κ : Kernel D (frontier D)) [IsMarkovKernel κ] (repκ : CanonicalWeakLiftKernel κ)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (f : C(frontier Ω,ℝ)) :
    let H := sobRigidHomeomorph T a
    let Q : frontier D → frontier Ω := fun y => ⟨H y, by
      change (y:E) ∈ H ⁻¹' frontier Ω
      rw [H.preimage_frontier,pre]
      exact y.property⟩
    let fd : C(frontier D,ℝ) := ⟨f ∘ Q, f.continuous.comp
      ((H.continuous.comp continuous_subtype_val).subtype_mk (fun y => (Q y).property))⟩
    ∀ x ∈ D, harmonicBorelExtension κ (⇑fd) x = harmonicBorelExtension η (⇑f) (H x) := by
  classical
  dsimp only
  let H := sobRigidHomeomorph T a
  have hB (y : frontier D) : H y ∈ frontier Ω := by
    change (y:E) ∈ H ⁻¹' frontier Ω
    rw [H.preimage_frontier,pre]
    exact y.property
  let Q : frontier D → frontier Ω := fun y => ⟨H y,hB y⟩
  let fd : C(frontier D,ℝ) := ⟨f ∘ Q, f.continuous.comp
    ((H.continuous.comp continuous_subtype_val).subtype_mk hB)⟩
  let v := harmonicBorelExtension κ (⇑fd)
  let u := harmonicBorelExtension η (⇑f)
  let w := u ∘ H
  let z := v-w
  letI : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (bD.closure.subset frontier_subset_closure))
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (bΩ.closure.subset frontier_subset_closure))
  obtain ⟨vh,vb⟩ := canonical_rigid_classical_continuous_dirichlet.{0} oD bD chD R0 subD κ repκ fd
  obtain ⟨uh,ub⟩ := canonical_rigid_classical_continuous_dirichlet.{0} oΩ bΩ chΩ S0 subΩ η repη f
  have Hd (x : E) (hx : x ∈ D) : H x ∈ Ω := by
    change x ∈ H ⁻¹' Ω
    rwa [pre]
  have Hs : ContDiff ℝ ∞ H := T.toContinuousLinearEquiv.contDiff.add contDiff_const
  have vs : ContDiffOn ℝ ∞ v D := harmonicBorelExtension_smooth oD R0 subD
    (Nat.succ_pos d) κ repκ fd.continuous.measurable (norm_nonneg fd) fd.norm_coe_le_norm
  have us : ContDiffOn ℝ ∞ u Ω := harmonicBorelExtension_smooth oΩ S0 subΩ
    (Nat.succ_pos d) η repη f.continuous.measurable (norm_nonneg f) f.norm_coe_le_norm
  have ws : ContDiffOn ℝ ∞ w D := us.comp Hs.contDiffOn Hd
  have wh : HarmonicOnNhd w D := fun x hx => harmonicAt_comp_rigid_motion T a (uh (H x) (Hd x hx))
  have zs : ContDiffOn ℝ ∞ z D := vs.sub ws
  have zh : HarmonicOnNhd z D := by
    have e : z = v+(-1:ℝ) • w := by funext y; simp [z,sub_eq_add_neg]
    exact e.symm ▸ (vh.add (wh.const_smul (c:=(-1:ℝ))))
  have zhneg : HarmonicOnNhd (-z) D := by
    have e : -z = (-1:ℝ) • z := by funext y; simp
    exact e.symm ▸ (zh.const_smul (c:=(-1:ℝ)))
  intro x hx
  let hX : D := ⟨x,hx⟩
  have lim (b : frontier D) : Tendsto z (𝓝[D] (b:E)) (𝓝 0) := by
    let q (y : E) : D := if hy : y ∈ D then ⟨y,hy⟩ else hX
    have eq : (fun y => (q y:E)) =ᶠ[𝓝[D] (b:E)] id := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [q,hy]
    have tq : Tendsto (fun y => (q y:E)) (𝓝[D] (b:E)) (𝓝 (b:E)) :=
      (show Tendsto id (𝓝[D] (b:E)) (𝓝 (b:E)) from nhdsWithin_le_nhds).congr' eq.symm
    let j (y : E) : Ω := ⟨H (q y),Hd _ (q y).property⟩
    have tj : Tendsto (fun y => (j y:E)) (𝓝[D] (b:E)) (𝓝 (Q b:E)) :=
      (H.continuous.continuousAt.tendsto.comp tq)
    have Tv := (vb b q tq).congr' (eq.mono fun y e => congrArg v e)
    have Tu := (ub (Q b) j tj).congr' (eq.mono fun y e => congrArg w e)
    have hz := Tv.sub Tu
    change Tendsto z (𝓝[D] (b:E)) (𝓝 (f (Q b)-f (Q b))) at hz
    simpa only [sub_self] using hz
  have nz : ∀ y ∈ frontier D, ∀ ε > (0:ℝ), ∀ᶠ y' in 𝓝[D] y, z y' ≤ ε := by
    intro b hb ε ep
    exact ((lim ⟨b,hb⟩).eventually (Iio_mem_nhds ep)).mono fun _ h => h.le
  have nn : ∀ y ∈ frontier D, ∀ ε > (0:ℝ), ∀ᶠ y' in 𝓝[D] y, -z y' ≤ ε := by
    intro b hb ε ep
    have u := (lim ⟨b,hb⟩).neg
    rw [neg_zero] at u
    exact (u.eventually (Iio_mem_nhds ep)).mono fun _ h => h.le
  have xp := smooth_harmonic_nonpositive_of_boundary_limsup oD bD.isCompact_closure nD zs zh nz x hx
  have xn := smooth_harmonic_nonpositive_of_boundary_limsup oD bD.isCompact_closure nD
    zs.neg zhneg nn x hx
  have eqVW : v x = w x := sub_eq_zero.mp (le_antisymm xp (neg_nonpos.mp xn))
  exact eqVW

set_option maxHeartbeats 1600000 in
theorem canonical_green_rigid_covariance
    (T : E ≃ₗᵢ[ℝ] E) (a : E) {D Ω : Set E}
    (pre : (sobRigidHomeomorph T a) ⁻¹' Ω = D)
    (oD : IsOpen D) (bD : Bornology.IsBounded D) (chD : HasRigidLipschitzBoundaryCharts D)
    (nD : D ≠ univ)
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (chΩ : HasRigidLipschitzBoundaryCharts Ω)
    {R S : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S)
    (subD : D ⊆ closedBall 0 R) (subΩ : Ω ⊆ closedBall 0 S)
    (κ : Kernel D (frontier D)) [IsMarkovKernel κ] (repκ : CanonicalWeakLiftKernel κ)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (p : D) :
    let H := sobRigidHomeomorph T a
    let q : Ω := ⟨H p, by change (p:E) ∈ H ⁻¹' Ω; rw [pre]; exact p.property⟩
    ∀ x ∈ D, canonicalGreenCandidate oD κ p x = canonicalGreenCandidate oΩ η q (H x) := by
  dsimp only
  let H := sobRigidHomeomorph T a
  let q : Ω := ⟨H p, by change (p:E) ∈ H ⁻¹' Ω; rw [pre]; exact p.property⟩
  let f := fundamentalBoundaryData oΩ q
  have hB (y : frontier D) : H y ∈ frontier Ω := by
    change (y:E) ∈ H ⁻¹' frontier Ω
    rw [H.preimage_frontier,pre]
    exact y.property
  let Q : frontier D → frontier Ω := fun y => ⟨H y,hB y⟩
  let fd : C(frontier D,ℝ) := ⟨f ∘ Q, f.continuous.comp
    ((H.continuous.comp continuous_subtype_val).subtype_mk hB)⟩
  have eqB : fd = fundamentalBoundaryData oD p := by
    ext y
    change sourceFundamentalPotential (T (p:E)+a) (T (y:E)+a) =
      sourceFundamentalPotential (p:E) (y:E)
    exact sourceFundamentalPotential_rigid T a y p
  intro x hx
  have he : harmonicBorelExtension κ (⇑fd) x = harmonicBorelExtension η (⇑f) (H x) :=
    canonical_dirichlet_rigid_covariance T a pre oD bD chD nD oΩ bΩ chΩ R0 S0
      subD subΩ κ repκ η repη f x hx
  rw [eqB] at he
  change sourceFundamentalPotential (p:E) x - harmonicBorelExtension κ (⇑(fundamentalBoundaryData oD p)) x =
    sourceFundamentalPotential (T (p:E)+a) (T x+a)-harmonicBorelExtension η (⇑f) (H x)
  rw [he,sourceFundamentalPotential_rigid]

set_option maxHeartbeats 1600000 in
theorem canonical_harmonic_pairing_rigid_covariance
    (T : E ≃ₗᵢ[ℝ] E) (a : E) {D Ω : Set E}
    (pre : (sobRigidHomeomorph T a) ⁻¹' Ω = D)
    (oD : IsOpen D) (bD : Bornology.IsBounded D) (chD : HasRigidLipschitzBoundaryCharts D)
    (nD : D ≠ univ)
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (chΩ : HasRigidLipschitzBoundaryCharts Ω)
    {R S : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S)
    (subD : D ⊆ closedBall 0 R) (subΩ : Ω ⊆ closedBall 0 S)
    (κ : Kernel D (frontier D)) [IsMarkovKernel κ] (repκ : CanonicalWeakLiftKernel κ)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (p : D) {f : E → ℝ} (fc : Continuous f) :
    let H := sobRigidHomeomorph T a
    let q : Ω := ⟨H p, by change (p:E) ∈ H ⁻¹' Ω; rw [pre]; exact p.property⟩
    (∫ x, (f ∘ H) x ∂ambientHarmonicFiber κ p) = ∫ x, f x ∂ambientHarmonicFiber η q := by
  dsimp only
  let H := sobRigidHomeomorph T a
  let q : Ω := ⟨H p, by change (p:E) ∈ H ⁻¹' Ω; rw [pre]; exact p.property⟩
  let fb : C(frontier Ω,ℝ) := ⟨f ∘ Subtype.val,fc.comp continuous_subtype_val⟩
  have hB (y : frontier D) : H y ∈ frontier Ω := by
    change (y:E) ∈ H ⁻¹' frontier Ω
    rw [H.preimage_frontier,pre]
    exact y.property
  let Q : frontier D → frontier Ω := fun y => ⟨H y,hB y⟩
  let fd : C(frontier D,ℝ) := ⟨fb ∘ Q, fb.continuous.comp
    ((H.continuous.comp continuous_subtype_val).subtype_mk hB)⟩
  have he : harmonicBorelExtension κ (⇑fd) (p:E) = harmonicBorelExtension η (⇑fb) (H p) :=
    canonical_dirichlet_rigid_covariance T a pre oD bD chD nD oΩ bΩ chΩ R0 S0
      subD subΩ κ repκ η repη fb p p.property
  have right : harmonicBorelExtension η (⇑fb) (H p) = ∫ y, fb y ∂η q := by
    unfold harmonicBorelExtension
    exact dif_pos q.property
  have left : harmonicBorelExtension κ (⇑fd) (p:E) = ∫ y, fd y ∂κ p := by
    unfold harmonicBorelExtension
    exact dif_pos p.property
  rw [left,right] at he
  unfold ambientHarmonicFiber
  rw [integral_map measurable_subtype_coe.aemeasurable (fc.comp H.continuous).aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable fc.aestronglyMeasurable]
  exact he

#print axioms canonical_harmonic_pairing_rigid_covariance
#print axioms canonical_green_rigid_covariance
#print axioms canonical_dirichlet_rigid_covariance
end
end WassersteinHarmonicMapUniqueness
