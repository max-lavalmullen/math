import MathProofs.WassersteinCanonicalPatchWeakCaccioppoli
import MathProofs.WassersteinCanonicalFlatTraceBundle
import MathProofs.WassersteinActualGreenMomentLimit
import MathProofs.WassersteinGraphGreenRellichFromTrace
import MathProofs.WassersteinWeakRellichProjectedBounds
import MathProofs.WassersteinPatchBulkIntegrability
import MathProofs.WassersteinRellichProjectedFluxBound

/-! One shared normal gradient trace identifies canonical harmonic
measure and gives its projected dual bound on a smooth local patch.
No classical Green extension at the boundary is assumed. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "E" => SourceEuclidean (d+1)
local notation "ℒX" => (volume : Measure X)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 5500000 in
theorem canonical_patch_dual_bound_from_inward_trace
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L : ℝ} (L0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L)
    {M : ℝ≥0} (lip : LipschitzWith M (fderiv ℝ g))
    (c : E) {r : ℝ} (r0 : 0 < r)
    (geom : ∀ x ∈ ball c (3*r),
      x ∈ (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ↔ x ∈ flatPositiveSide i)
    (loc : (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (3*r) ⊆
      (euclideanGraphChart i g gs.continuous) ⁻¹' (Ω \ closedBall (p:E) s))
    (cB : X) {rB T : ℝ} (rB0 : 0 < rB) (T0 : 0 < T)
    (strip : closedBall cB rB ×ˢ Ioo (0:ℝ) T ⊆ (rellichVerticalSplit i) ⁻¹'
      ((euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (r/2)))
    (bd : ∀ x ∈ closedBall cB rB, rellichVerticalSplit i (x,g x) ∈ frontier Ω)
    {χ f : E → ℝ} (cs : ContDiff ℝ 1 χ) (cc : HasCompactSupport χ) (χ0 : ∀ x, 0 ≤ χ x)
    (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (away : (p:E) ∉ tsupport f)
    (shape : ∀ x ∈ tsupport f, x ∈ Ω ↔ x ∈ rellichSmoothEpigraph i g)
    (safeχ : rellichSmoothEpigraph i g ∩ tsupport χ ⊆ Ω \ closedBall (p:E) s)
    (safef : rellichSmoothEpigraph i g ∩ tsupport f ⊆ Ω \ closedBall (p:E) s)
    (outχ : ∀ x ∉ closedBall cB rB, ∀ t ∈ Ioo (0:ℝ) T, χ (flatChart i g gs.continuous (x,t)) = 0)
    (outf : ∀ x ∉ closedBall cB rB, ∀ t ∈ Ioo (0:ℝ) T, flatChart i g gs.continuous (x,t) ∉ tsupport f)
    (cut : ∀ x, f x ≠ 0 → χ x = 1)
    {K : ℝ} (K0 : 0 ≤ K)
    (bulk : (1+L^2)*(∫ x in rellichSmoothEpigraph i g, 3*‖graphVertical i‖*‖fderiv ℝ χ x‖*
      ‖gradient (canonicalGreenCandidate oΩ κ p) x‖^2 ∂ℒ) ≤ K^2) :
    (∫ y : frontier Ω, f y ∂κ p) ≤ (fundamentalFluxConstant (d+1))⁻¹ *
      (K*Real.sqrt (∫ x in closedBall cB rB, (f (rellichGraphPoint i g x))^2 ∂ℒX)) := by
  classical
  let A := rellichVerticalSplit i
  let C := euclideanGraphChart i g gs.continuous
  let B := closedBall cB rB
  let ρ := (ℒX).restrict B
  have Bc : IsCompact B := isCompact_closedBall cB rB
  let u := canonicalGreenCandidate oΩ κ p
  let v := u ∘ C
  let q (x : X) := 1+‖gradient g x‖^2
  let χb (x : X) := χ (rellichGraphPoint i g x)
  let fb (x : X) := f (rellichGraphPoint i g x)
  let D := rellichSmoothEpigraph i g
  obtain ⟨m,n,θ,t0,tG,tTan⟩ := canonicalGreen_flattened_trace_bundle oΩ bΩ ch
    R0 sub κ rep hd p s0 inside i gs hL lip c r0 geom loc cB rB0 T0 strip bd
  let S (t : ℝ) : Lp ℝ 2 ρ := if ht : t ∈ Ioo (0:ℝ) T then
    (m t ht).toLp (fun x => v (A (x,t))) else 0
  let G (j : Fin (d+1)) (t : ℝ) : Lp ℝ 2 ρ := if ht : t ∈ Ioo (0:ℝ) T then
    (n j t ht).toLp (fun x => inner ℝ (gradient v (A (x,t))) (EuclideanSpace.basisFun (Fin (d+1)) ℝ j))
    else 0
  have rS (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : (⇑(S t)) =ᵐ[ρ]
      (fun x => u (flatChart i g gs.continuous (x,t))) := by
    rw [show S t = _ from dif_pos ht]
    exact (m t ht).coeFn_toLp.mono fun x hx => hx.trans
      (congrArg u (euclideanGraphChart_at_split i gs.continuous (x,t)))
  have rG (j : Fin (d+1)) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : (⇑(G j t)) =ᵐ[ρ]
      (fun x => inner ℝ (gradient v (A (x,t))) (EuclideanSpace.basisFun (Fin (d+1)) ℝ j)) := by
    rw [show G j t = _ from dif_pos ht]
    exact (n j t ht).coeFn_toLp
  have tT (j : Fin d) : Tendsto (G (i.succAbove j)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [← tTan j]
    exact tG _
  have oW : IsOpen (Ω \ closedBall (p:E) s) := oΩ.sdiff isClosed_closedBall
  have sm (x : E) (hx : x ∈ Ω \ closedBall (p:E) s) : ContDiffAt ℝ ∞ u x :=
    ((canonicalGreenCandidate_contDiffOn_away oΩ bΩ R0 sub κ rep p s0) x hx).contDiffAt
      (oW.mem_nhds hx)
  have harm (x : E) (hx : x ∈ Ω \ closedBall (p:E) s) : Δ u x = 0 := by
    have ne : x ≠ (p:E) := fun e => hx.2 (e.symm ▸ mem_closedBall_self s0.le)
    exact ((canonicalGreenCandidate_dirichlet_properties.{0} oΩ bΩ ch R0 sub κ rep p).1
      x ⟨hx.1,ne⟩).2.eq_of_nhds
  have uD (x : X) (hx : x ∈ B) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) :
      DifferentiableAt ℝ u (flatChart i g gs.continuous (x,t)) := by
    have h := strip (show (x,t) ∈ B ×ˢ Ioo (0:ℝ) T from ⟨hx,ht⟩)
    have mD := loc ⟨h.1,ball_subset_ball (show r/2 ≤ 3*r by linarith) h.2⟩
    rw [← euclideanGraphChart_at_split i gs.continuous (x,t)]
    exact (sm _ mD).differentiableAt (by simp)
  have oD : IsOpen D := (isOpen_lt (((contDiff_infty.mp gs) 2).continuous.comp continuous_fst) continuous_snd).preimage
    (rellichVerticalSplit i).symm.continuous
  have mP : MeasurableSet (Ω \ closedBall (p:E) s) := oΩ.measurableSet.diff isClosed_closedBall.measurableSet
  obtain ⟨vG,vS,vD,_⟩ := canonicalGreenCandidate_boundary_zeroDirichlet_gradient
    oΩ bΩ R0 sub κ rep hd p s0 inside
  have fi := weak_green_bulk_integrable oD mP fs fc
    (fun x hx => (sm x (safef hx)).continuousAt) safef vG.val.1 vS
  have ri := weak_rellich_bulk_integrable oD mP cs cc
    (fun x hx => (contDiffAt_infty.mp (sm x (safeχ hx))) 2) safeχ vG.val.2 vD (graphVertical i)
  have rM : AEStronglyMeasurable (sourceTraceDivergence (cutoffRellichField u χ (graphVertical i)))
      ((ℒ).restrict D) := (sourceTraceDivergence_continuousOn oD (cutoffRellichField_local_smooth cs
    (fun x hx => (contDiffAt_infty.mp (sm x (safeχ hx))) 2) (graphVertical i))).aestronglyMeasurable oD.measurableSet
  have slope (x : X) : ‖gradient g x‖ ≤ L := by
    change ‖(InnerProductSpace.toDual ℝ X).symm (fderiv ℝ g x)‖ ≤ L
    rw [LinearIsometryEquiv.norm_map]
    exact hL x
  have Pc : Continuous (rellichGraphPoint i g) :=
    (rellichVerticalSplit i).continuous.comp (continuous_id.prodMk gs.continuous)
  have P0 (x : X) : flatChart i g gs.continuous (x,0) = rellichGraphPoint i g x := by
    change A (x,0+g x) = A (x,g x)
    rw [zero_add]
  have rTrace := actual_cutoff_rellich_inward_moment i gs cs cc
    Bc.isClosed.measurableSet T0 L0 slope uD outχ G (θ i) rG tT (tG i)
  simp_rw [P0] at rTrace
  have gTrace := actual_green_test_inward_moment i gs fs fc Bc T0 L0 slope uD outf
    S G (θ i) rS rG t0 tT (tG i)
  simp_rw [P0] at gTrace
  have eRel := epigraph_rellich_estimate_of_inward_trace i ((contDiff_infty.mp gs) 2)
    cs cc (fun x hx => (contDiffAt_infty.mp (sm x (safeχ hx))) 2)
    (fun x hx => harm x (safeχ hx)) (graphVertical i) ri rM rTrace
  have gRep := canonical_boundary_patch_green_inward_trace oΩ R0 sub κ rep hd p i
    ((contDiff_infty.mp gs) 2) fs fc away shape fi
    (fun x hx => (contDiffAt_infty.mp (sm x (safef hx))) 2)
    (fun x hx => harm x (safef hx)) gTrace
  obtain ⟨H,hH⟩ := cc.exists_bound_of_continuous cs.continuous
  have H0 : 0 ≤ H := (norm_nonneg _).trans (hH 0)
  have qC : Continuous q := continuous_const.add
    (((sourceGradient_contDiff_one ((contDiff_infty.mp gs) 2)).continuous).norm.pow 2)
  have qb (x : X) : 1 ≤ q x ∧ q x ≤ 1+L^2 := by
    constructor
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (slope x) 2) _
  haveI : IsFiniteMeasure ρ := ⟨by
    rw [show ρ = (ℒX).restrict B from rfl,Measure.restrict_apply_univ]; exact Bc.measure_lt_top⟩
  have fL : MemLp fb 2 ρ :=
    ((fs.continuous.comp Pc).memLp_of_hasCompactSupport (compactSupport_rellichGraph_comp i fc)).mono_measure
      Measure.restrict_le_self
  have bound := signed_projected_flux_test_of_weak_rellich (μ:=ρ) (cs.continuous.comp Pc).measurable
    qC.measurable H0 L0 (fun x => ⟨χ0 _,(le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hH (rellichGraphPoint i g x))⟩)
    qb (θ i) K0 eRel bulk fL (fun x hx => cut _ hx)
  rw [gRep]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (fundamentalFluxConstant_pos hd).le)
  convert bound using 1
  congr 1
  funext x
  change fb x*q x*θ i x = fb x*(q x*θ i x)
  ring

set_option maxHeartbeats 5500000 in
theorem canonical_smooth_patch_quantitative_projected_dual
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L : ℝ} (L0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L)
    {M : ℝ≥0} (lip : LipschitzWith M (fderiv ℝ g))
    (c : E) {r : ℝ} (r0 : 0 < r)
    (geom : ∀ x ∈ ball c (3*r),
      x ∈ (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ↔ x ∈ flatPositiveSide i)
    (loc : (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (3*r) ⊆
      (euclideanGraphChart i g gs.continuous) ⁻¹' (Ω \ closedBall (p:E) s))
    (cB : X) {rB T : ℝ} (rB0 : 0 < rB) (T0 : 0 < T)
    (strip : closedBall cB rB ×ˢ Ioo (0:ℝ) T ⊆ (rellichVerticalSplit i) ⁻¹'
      ((euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (r/2)))
    (bd : ∀ x ∈ closedBall cB rB, rellichVerticalSplit i (x,g x) ∈ frontier Ω)
    {χ f : E → ℝ} (cs : ContDiff ℝ 1 χ) (cc : HasCompactSupport χ) (χ0 : ∀ x, 0 ≤ χ x)
    (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (away : (p:E) ∉ tsupport f)
    (shape : ∀ x ∈ tsupport f, x ∈ Ω ↔ x ∈ rellichSmoothEpigraph i g)
    (safeχ : rellichSmoothEpigraph i g ∩ tsupport χ ⊆ Ω \ closedBall (p:E) s)
    (safef : rellichSmoothEpigraph i g ∩ tsupport f ⊆ Ω \ closedBall (p:E) s)
    (outχ : ∀ x ∉ closedBall cB rB, ∀ t ∈ Ioo (0:ℝ) T, χ (flatChart i g gs.continuous (x,t)) = 0)
    (outf : ∀ x ∉ closedBall cB rB, ∀ t ∈ Ioo (0:ℝ) T, flatChart i g gs.continuous (x,t) ∉ tsupport f)
    (cut : ∀ x, f x ≠ 0 → χ x = 1)
    {ψ : E → ℝ} (ps : ContDiff ℝ ∞ ψ) (pc : HasCompactSupport ψ)
    (shapeψ : ∀ x ∈ tsupport ψ, x ∈ Ω ↔ x ∈ rellichSmoothEpigraph i g)
    (awayψ : Disjoint (tsupport ψ) (closedBall (p:E) s))
    {C0 : ℝ} (C0n : 0 ≤ C0) (nested : ∀ x, ‖fderiv ℝ χ x‖ ≤ C0*(ψ x)^2) :
    (∫ y : frontier Ω, f y ∂κ p) ≤ (fundamentalFluxConstant (d+1))⁻¹ *
      (Real.sqrt (((1+L^2)*(12*C0))*(∫ x in rellichSmoothEpigraph i g,
        (canonicalGreenCandidate oΩ κ p x)^2*‖gradient ψ x‖^2 ∂ℒ)) *
        Real.sqrt (∫ x in closedBall cB rB, (f (rellichGraphPoint i g x))^2 ∂ℒX)) := by
  let D := rellichSmoothEpigraph i g
  let u := canonicalGreenCandidate oΩ κ p
  let Q := closedBall (p:E) s
  let V := Ω \ Q
  let Eψ := ∫ x in D, (u x)^2*‖gradient ψ x‖^2 ∂ℒ
  let K := Real.sqrt (((1+L^2)*(12*C0))*Eψ)
  have oD : IsOpen D := (isOpen_lt (((contDiff_infty.mp gs) 2).continuous.comp continuous_fst) continuous_snd).preimage
    (rellichVerticalSplit i).symm.continuous
  have mP : MeasurableSet V := oΩ.measurableSet.diff isClosed_closedBall.measurableSet
  have safeψ : D ∩ tsupport ψ ⊆ V := fun x h =>
    ⟨(shapeψ x h.2).mpr h.1,fun hx => disjoint_left.mp awayψ h.2 hx⟩
  have oP : IsOpen V := oΩ.sdiff isClosed_closedBall
  have sm (x : E) (hx : x ∈ V) : ContDiffAt ℝ ∞ u x :=
    ((canonicalGreenCandidate_contDiffOn_away oΩ bΩ R0 sub κ rep p s0) x hx).contDiffAt (oP.mem_nhds hx)
  obtain ⟨v,_,vg,_⟩ := canonicalGreenCandidate_boundary_zeroDirichlet_gradient
    oΩ bΩ R0 sub κ rep hd p s0 inside
  have ri := weak_rellich_bulk_integrable oD mP cs cc
    (fun x hx => (contDiffAt_infty.mp (sm x (safeχ hx))) 2) safeχ v.val.2 vg (graphVertical i)
  have gi := weak_patch_cutoff_gradient_sq_integrable oD mP ps.continuous pc
    (fun x hx => (contDiffAt_infty.mp (sm x (safeψ hx))) 2) safeψ v.val.2 vg
  have Cv := canonical_green_patch_caccioppoli oΩ oD.measurableSet bΩ R0 sub κ rep hd p s0
    inside ps pc shapeψ awayψ
  have vert : ‖graphVertical i‖ = 1 := by
    unfold graphVertical
    rw [rellichVerticalSplit_vertical,EuclideanSpace.basisFun_apply,EuclideanSpace.norm_single,norm_one]
  have I : (∫ x in D, 3*‖graphVertical i‖*‖fderiv ℝ χ x‖*‖gradient u x‖^2 ∂ℒ) ≤
      (12*C0)*Eψ := by
    apply weak_bulk_rellich_caccioppoli_compose (ν := (ℒ).restrict D) ri gi C0n le_rfl _ Cv
    exact Eventually.of_forall fun x => by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (nested x) (show (0:ℝ) ≤ 3 by norm_num))
        (sq_nonneg ‖gradient u x‖)
      simpa only [vert,mul_one,mul_assoc] using h
  have E0 : 0 ≤ Eψ := by
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg (u x)) (sq_nonneg ‖gradient ψ x‖)
  have L2 : 0 ≤ 1+L^2 := by positivity
  have Cp : 0 ≤ 12*C0 := mul_nonneg (by norm_num) C0n
  have Karg : 0 ≤ ((1+L^2)*(12*C0))*Eψ := mul_nonneg (mul_nonneg L2 Cp) E0
  have Kb : (1+L^2)*(∫ x in D, 3*‖graphVertical i‖*‖fderiv ℝ χ x‖*‖gradient u x‖^2 ∂ℒ) ≤ K^2 := by
    dsimp only [K]
    rw [Real.sq_sqrt Karg]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left I L2
  exact canonical_patch_dual_bound_from_inward_trace oΩ bΩ ch R0 sub κ rep hd p s0 inside i gs L0 hL lip
    c r0 geom loc cB rB0 T0 strip bd cs cc χ0 fs fc away shape safeχ safef outχ outf cut
    (Real.sqrt_nonneg _) Kb

#print axioms canonical_smooth_patch_quantitative_projected_dual
#print axioms canonical_patch_dual_bound_from_inward_trace
end
end WassersteinHarmonicMapUniqueness
