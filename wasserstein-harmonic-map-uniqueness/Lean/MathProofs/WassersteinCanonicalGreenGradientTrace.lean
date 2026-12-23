import MathProofs.WassersteinCanonicalGreenWeakH2
import MathProofs.WassersteinChartWeakH2SliceTrace

/-! Every component of the actual classical flattened Green gradient has
a strong inward L² trace on compact substrips of a smooth patch. -/
open Set Filter Metric MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ℒX" => (volume : Measure X)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

theorem canonicalGreenCandidate_contDiffOn_away {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (p : Ω) {s : ℝ} (s0 : 0 < s) :
    ContDiffOn ℝ ∞ (canonicalGreenCandidate oΩ κ p) (Ω \ closedBall (p:E) s) := by
  intro x hx
  have ne : x ≠ (p:E) := fun he => hx.2 (he.symm ▸ mem_closedBall_self s0.le)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp
    (bΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  let data := fundamentalBoundaryData oΩ p
  exact ((sourceFundamentalPotential_contDiffAt ne).sub
    ((harmonicBorelExtension_smooth oΩ R0 sub (Nat.succ_pos d) κ rep
      data.continuous.measurable (norm_nonneg data) data.norm_coe_le_norm) x hx.1
        |>.contDiffAt (oΩ.mem_nhds hx.1))).contDiffWithinAt

theorem weakDerivative_transfer_scalar_on {U : Set E} (hU : MeasurableSet U)
    {f g q : E → ℝ} {z : E} (eq : f =ᵐ[(ℒ).restrict U] g)
    (w : weakDirectionalDerivative ℒ U z g q) :
    weakDirectionalDerivative ℒ U z f q := by
  intro ψ ps pc pu
  have P : ∀ᵐ x ∂ℒ, f x * fderiv ℝ ψ x z = g x * fderiv ℝ ψ x z := by
    filter_upwards [(ae_restrict_iff' hU).mp eq] with x hx
    by_cases m : x ∈ U
    · rw [hx m]
    · rw [fderiv_of_notMem_tsupport ℝ (fun he => m (pu he)),zero_apply,mul_zero,mul_zero]
  rw [integral_congr_ae P]
  exact w ψ ps pc pu

set_option maxHeartbeats 2300000 in
theorem canonicalGreen_flattened_component_strong_trace
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) {M : ℝ≥0} (lip : LipschitzWith M (fderiv ℝ g))
    (c : E) {r : ℝ} (r0 : 0 < r)
    (geom : ∀ x ∈ ball c (3*r),
      x ∈ (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ↔ x ∈ flatPositiveSide i)
    (loc : (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (3*r) ⊆
      (euclideanGraphChart i g gs.continuous) ⁻¹' (Ω \ closedBall (p:E) s))
    {B : Set X} (Bc : IsCompact B) {T : ℝ} (T0 : 0 < T)
    (strip : B ×ˢ Ioo (0:ℝ) T ⊆ (rellichVerticalSplit i) ⁻¹'
      ((euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (r/2)))
    (j : Fin (d+1)) :
    let u := canonicalGreenCandidate oΩ κ p ∘ euclideanGraphChart i g gs.continuous
    let f := fun x => inner ℝ (gradient u x) (e j)
    ∃ (m : ∀ t ∈ Ioo (0:ℝ) T, MemLp (fun x => f (rellichVerticalSplit i (x,t))) 2
        ((ℒX).restrict B)) (a : Lp ℝ 2 ((ℒX).restrict B)),
      Tendsto (fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (m t h).toLp
        (fun x => f (rellichVerticalSplit i (x,t))) else 0) (𝓝[>] 0) (𝓝 a) := by
  let C := euclideanGraphChart i g gs.continuous
  let U := C ⁻¹' Ω ∩ ball c (r/2)
  let W := Ω \ closedBall (p:E) s
  let G := canonicalGreenCandidate oΩ κ p
  let u := G ∘ C
  let f (x : E) := inner ℝ (gradient u x) (e j)
  have oU : IsOpen U := (oΩ.preimage C.continuous).inter isOpen_ball
  have oW : IsOpen W := oΩ.sdiff isClosed_closedBall
  have subUW : MapsTo C U W := fun x hx => loc ⟨hx.1,ball_subset_ball (show r/2 ≤ 3*r by linarith) hx.2⟩
  have ds := canonicalGreenCandidate_contDiffOn_away oΩ bΩ R0 sub κ rep p s0
  have cs := (euclideanGraphChart_smooth i gs).1
  have us : ContDiffOn ℝ ∞ u U := ds.comp cs.contDiffOn subUW
  have xf : ∀ x ∈ U, gradient u x = chartFiber C x (gradient G (C x)) := by
    intro x hx
    exact gradient_pullback_formula (cs.differentiable (by simp) x)
      (((ds _ (subUW hx)).contDiffAt (oW.mem_nhds (subUW hx))).differentiableAt (by simp))
  have fs : ContDiffOn ℝ 1 f U := by
    have df : ContDiffOn ℝ 1 (fderiv ℝ u) U := by
      exact ((contDiffOn_infty.mp us) 2).fderiv_of_isOpen oU (by norm_num)
    have gr : ContDiffOn ℝ 1 (gradient u) U :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn df
    exact gr.inner ℝ contDiffOn_const
  obtain ⟨v,_,vg,vH⟩ := canonicalGreen_flattened_weak_H2 oΩ bΩ R0 sub κ rep hd p s0 inside i gs
    hL lip c r0 geom loc
  obtain ⟨w,hw⟩ := vH i j
  have ef : f =ᵐ[(ℒ).restrict U] fun x => v.val.2 x j := by
    filter_upwards [vg,ae_restrict_mem oU.measurableSet] with x hx hU
    change inner ℝ (gradient u x) (e j) = _
    change chartFiber C x (gradient G (C x)) = v.val.2 x at hx
    rw [xf x hU,hx,euclidean_gradient_coordinate_inner]
  have wf := weakDerivative_transfer_scalar_on oU.measurableSet ef hw
  rw [← rellichVerticalSplit_vertical i] at wf
  exact chart_component_strong_inward_trace i oU fs w wf Bc T0 strip

#print axioms canonicalGreen_flattened_component_strong_trace
end
end WassersteinHarmonicMapUniqueness
