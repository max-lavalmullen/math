import MathProofs.WassersteinCanonicalPatchProjectedDual
import MathProofs.WassersteinPhysicalCapInwardGeometry
import MathProofs.WassersteinRellichNestedCapCutoffs

/-! Instantiate the genuine canonical inward estimate on physical caps
in a smooth graph chart. A single slope bound controls geometry and
constants, with a separate finite but unrestricted Hessian bound. -/
open Set Metric Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff NNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ℒX" => (volume : Measure X)

def canonicalPhysicalCapCutoffConstant (n : ℕ) : ℝ :=
  Classical.choose (rellich_nested_cap_cutoffs (d:=n))

theorem canonicalPhysicalCapCutoffConstant_pos (n : ℕ) :
    0 < canonicalPhysicalCapCutoffConstant n :=
  (Classical.choose_spec (rellich_nested_cap_cutoffs (d:=n))).1

set_option maxHeartbeats 3200000 in
theorem canonical_smooth_physical_cap_projected_dual
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L M : ℝ≥0} (gl : LipschitzWith L g) (lip : LipschitzWith M (fderiv ℝ g))
    (x₀ : X) {r : ℝ} (r0 : 0 < r)
    (shape : ∀ z ∈ ball (rellichGraphPoint i g x₀) (3*((L:ℝ)+2)*r),
      z ∈ Ω ↔ z ∈ rellichSmoothEpigraph i g)
    (separate : Disjoint (ball (rellichGraphPoint i g x₀) (3*((L:ℝ)+2)*r)) (closedBall (p:E) s))
    {t : ℝ} (t0 : 0 < t) (ht : 16*t ≤ r) :
    let C := canonicalPhysicalCapCutoffConstant (d+1)
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ ball (rellichGraphPoint i g x₀) (4*t) ∧
      (∀ x, ‖fderiv ℝ ψ x‖ ≤ C/t) ∧
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ closedBall (rellichGraphPoint i g x₀) t →
      (∫ z : frontier Ω, f z ∂κ p) ≤ (fundamentalFluxConstant (d+1))⁻¹ *
        (Real.sqrt (((1+(L:ℝ)^2)*(12*(C/t)))*(∫ x in rellichSmoothEpigraph i g,
          (canonicalGreenCandidate oΩ κ p x)^2*‖gradient ψ x‖^2 ∂ℒ)) *
          Real.sqrt (∫ x in closedBall x₀ (r/4), (f (rellichGraphPoint i g x))^2 ∂ℒX)) := by
  let A := rellichVerticalSplit i
  let c := A (x₀,0)
  let y := rellichGraphPoint i g x₀
  let D := rellichSmoothEpigraph i g
  let Q := closedBall (p:E) s
  obtain ⟨geom,loc,strip,bd⟩ := physical_epigraph_ball_gives_inward_geometry i gl x₀ r0 oΩ shape separate
  let C := canonicalPhysicalCapCutoffConstant (d+1)
  have C0 := canonicalPhysicalCapCutoffConstant_pos (d+1)
  have ex := (Classical.choose_spec (rellich_nested_cap_cutoffs (d:=d+1))).2
  obtain ⟨χ,ψ,χs,ψs,χc,ψc,χb,χone,χU,ψU,nested,db⟩ := ex y t0
  have L0 : 0 ≤ (L:ℝ) := L.coe_nonneg
  have slope (z : X) : ‖fderiv ℝ g z‖ ≤ (L:ℝ) := norm_fderiv_le_of_lipschitz ℝ gl
  have R₄ : 4*t < 3*((L:ℝ)+2)*r := by
    have h := mul_nonneg L0 r0.le
    nlinarith only [h,ht,t0,r0]
  have χE : tsupport χ ⊆ ball y (3*((L:ℝ)+2)*r) :=
    χU.trans (ball_subset_ball (by linarith))
  have ψE : tsupport ψ ⊆ ball y (3*((L:ℝ)+2)*r) :=
    ψU.trans (ball_subset_ball R₄.le)
  have S (z : E) (hz : z ∈ D) (hq : z ∈ ball y (3*((L:ℝ)+2)*r)) : z ∈ Ω \ Q :=
    ⟨(shape z hq).mpr hz,fun h => disjoint_left.mp separate hq h⟩
  have safeχ : D ∩ tsupport χ ⊆ Ω \ Q := fun z hz => S z hz.1 (χE hz.2)
  have B (z : E) (hz : z ∈ tsupport ψ) : z ∈ Ω ↔ z ∈ D := shape z (ψE hz)
  have awayψ : Disjoint (tsupport ψ) Q := disjoint_left.mpr
    (fun z hz hq => disjoint_left.mp separate (ψE hz) hq)
  have yx : graphHorizontal i y = x₀ := by
    change (A.symm (A (x₀,g x₀))).1 = x₀
    rw [A.symm_apply_apply]
  have χbase : tsupport χ ⊆ closedBall y (r/4) :=
    χU.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have noχ := graph_cutoff_support_projects_into_cap i gs.continuous χbase
  rw [yx] at noχ
  have outχ : ∀ x ∉ closedBall x₀ (r/4), ∀ ε ∈ Ioo (0:ℝ) (r/4), χ (flatChart i g gs.continuous (x,ε)) = 0 :=
    fun x hx ε _ => image_eq_zero_of_notMem_tsupport (noχ x hx ε)
  refine ⟨ψ,ψs,ψc,ψU,db,?_⟩
  intro f fs fc hf
  have fE := hf.trans ((closedBall_subset_ball (show t < 3*((L:ℝ)+2)*r by linarith)))
  have shapeF (z : E) (hz : z ∈ tsupport f) : z ∈ Ω ↔ z ∈ D := shape z (fE hz)
  have away : (p:E) ∉ tsupport f := fun h => disjoint_left.mp separate (fE h)
    (mem_closedBall_self s0.le)
  have safef : D ∩ tsupport f ⊆ Ω \ Q := fun z hz => S z hz.1 (fE hz.2)
  have fbase : tsupport f ⊆ closedBall y (r/4) :=
    hf.trans (closedBall_subset_closedBall (by linarith))
  have nof := graph_cutoff_support_projects_into_cap i gs.continuous fbase
  rw [yx] at nof
  have outf (x : X) (hx : x ∉ closedBall x₀ (r/4)) (ε : ℝ) (_ : ε ∈ Ioo (0:ℝ) (r/4)) :
      flatChart i g gs.continuous (x,ε) ∉ tsupport f := nof x hx ε
  exact canonical_smooth_patch_quantitative_projected_dual oΩ bΩ ch R0 sub κ rep hd p s0 inside
    i gs L0 slope lip c r0 geom loc x₀ (by positivity) (by positivity) strip bd
    ((contDiff_infty.mp χs) 1) χc (fun z => (χb z).1) fs fc away shapeF safeχ safef outχ outf
    (fun z hz => χone z (hf (subset_tsupport f hz))) ψs ψc B awayψ (div_nonneg C0.le t0.le) nested

#print axioms canonical_smooth_physical_cap_projected_dual
end
end WassersteinHarmonicMapUniqueness
