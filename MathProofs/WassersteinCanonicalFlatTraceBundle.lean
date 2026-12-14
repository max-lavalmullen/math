import MathProofs.WassersteinCanonicalGreenScalarTrace
import MathProofs.WassersteinFlatTangentialSliceZero
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! On a closed horizontal ball the actual canonical Green scalar trace
is zero and only the vertical component of the strong gradient trace
can be nonzero. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒX" => (volume : Measure X)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

theorem volume_restrict_closedBall_eq_ball_for_positive (c : X) {r : ℝ} (hr : 0 < r) :
    (ℒX).restrict (closedBall c r) = (ℒX).restrict (ball c r) := by
  apply Measure.restrict_congr_set
  have h : ∀ᵐ x ∂(ℒX), x ∉ sphere c r := by
    rw [ae_iff]
    simpa only [not_not] using addHaar_sphere_of_ne_zero ℒX c hr.ne'
  filter_upwards [h] with x hx
  change (dist x c ≤ r) = (dist x c < r)
  apply propext
  exact ⟨fun le => lt_of_le_of_ne le hx,le_of_lt⟩

set_option maxHeartbeats 2200000 in
theorem canonicalGreen_flattened_trace_bundle
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) {M : ℝ≥0} (lip : LipschitzWith M (fderiv ℝ g))
    (c : E) {r : ℝ} (r0 : 0 < r)
    (geom : ∀ x ∈ ball c (3*r),
      x ∈ (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ↔ x ∈ flatPositiveSide i)
    (loc : (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (3*r) ⊆
      (euclideanGraphChart i g gs.continuous) ⁻¹' (Ω \ closedBall (p:E) s))
    (cB : X) {rB T : ℝ} (rB0 : 0 < rB) (T0 : 0 < T)
    (strip : closedBall cB rB ×ˢ Ioo (0:ℝ) T ⊆ (rellichVerticalSplit i) ⁻¹'
      ((euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (r/2)))
    (bd : ∀ x ∈ closedBall cB rB, rellichVerticalSplit i (x,g x) ∈ frontier Ω) :
    let C := euclideanGraphChart i g gs.continuous
    let A := rellichVerticalSplit i
    let B := closedBall cB rB
    let ρ := (ℒX).restrict B
    let u := canonicalGreenCandidate oΩ κ p ∘ C
    let G (j : Fin (d+1)) (x : X) (t : ℝ) := inner ℝ (gradient u (A (x,t))) (e j)
    ∃ (m : ∀ t ∈ Ioo (0:ℝ) T, MemLp (fun x => u (A (x,t))) 2 ρ)
      (n : ∀ (j : Fin (d+1)) (t : ℝ), t ∈ Ioo (0:ℝ) T → MemLp (fun x => G j x t) 2 ρ)
      (θ : Fin (d+1) → Lp ℝ 2 ρ),
      Tendsto (fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (m t h).toLp (fun x => u (A (x,t))) else 0)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ j, Tendsto (fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (n j t h).toLp (fun x => G j x t) else 0)
        (𝓝[>] 0) (𝓝 (θ j))) ∧
      ∀ j : Fin d, θ (i.succAbove j) = 0 := by
  classical
  let C := euclideanGraphChart i g gs.continuous
  let A := rellichVerticalSplit i
  let B := closedBall cB rB
  let O := ball cB rB
  let ρ := (ℒX).restrict B
  let u := canonicalGreenCandidate oΩ κ p ∘ C
  let U := C ⁻¹' Ω ∩ ball c (r/2)
  let W := Ω \ closedBall (p:E) s
  have oU : IsOpen U := (oΩ.preimage C.continuous).inter isOpen_ball
  have uW : MapsTo C U W := fun x hx => loc ⟨hx.1,ball_subset_ball (show r/2 ≤ 3*r by linarith) hx.2⟩
  have us : ContDiffOn ℝ ∞ u U :=
    (canonicalGreenCandidate_contDiffOn_away oΩ bΩ R0 sub κ rep p s0).comp
      (euclideanGraphChart_smooth i gs).1.contDiffOn uW
  haveI : IsFiniteMeasure ρ := ⟨by
    rw [show ρ = (ℒX).restrict B from rfl,Measure.restrict_apply_univ]
    exact (isCompact_closedBall cB rB).measure_lt_top⟩
  have hc : IsCompact B := isCompact_closedBall cB rB
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have m (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : MemLp (fun x => u (A (x,t))) 2 ρ := by
    have co : ContinuousOn (fun x => u (A (x,t))) B :=
      us.continuousOn.comp (A.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun x hx => strip ⟨hx,ht⟩)
    obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn co
    exact MemLp.of_bound (co.aestronglyMeasurable_of_isCompact hc hB) K
      ((ae_restrict_mem hB).mono fun x hx => hK x hx)
  have id (x : X) (t : ℝ) : C (A (x,t)) = A (x,t+g x) := by
    change A ((A.symm (A (x,t))).1,(A.symm (A (x,t))).2 + g (A.symm (A (x,t))).1) = _
    rw [A.symm_apply_apply]
  have same (t : ℝ) : (fun x => u (A (x,t))) =
      (fun x => canonicalGreenCandidate oΩ κ p (A (x,t+g x))) :=
    funext fun x => congrArg (canonicalGreenCandidate oΩ κ p) (id x t)
  have m' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : MemLp
      (fun x => canonicalGreenCandidate oΩ κ p (A (x,t+g x))) 2 ρ := same t ▸ m t ht
  have sΩ (z : X × ℝ) (hz : z ∈ B ×ˢ Ioo (0:ℝ) T) : A (z.1,z.2+g z.1) ∈ Ω :=
    (id z.1 z.2) ▸ (show A z ∈ U from strip hz).1
  have h0 := canonicalGreen_flattened_scalar_strong_zero oΩ bΩ ch R0 sub κ rep p i gs.continuous
    hc T0 bd sΩ m'
  have hzero : Tendsto (fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (m t h).toLp (fun x => u (A (x,t))) else 0)
      (𝓝[>] 0) (𝓝 0) := by
    refine h0.congr ?_
    intro t
    by_cases ht : t ∈ Ioo (0:ℝ) T
    · rw [dif_pos ht,dif_pos ht]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => congrFun (same t).symm x)
    · rw [dif_neg ht,dif_neg ht]
  have all (j : Fin (d+1)) := canonicalGreen_flattened_component_strong_trace oΩ bΩ R0 sub
    κ rep hd p s0 inside i gs hL lip c r0 geom loc hc T0 strip j
  choose n θ hθ using all
  refine ⟨m,n,θ,hzero,hθ,?_⟩
  intro j
  let z := EuclideanSpace.basisFun (Fin d) ℝ j
  have eZ : A (z,0) = e (i.succAbove j) := rellichVerticalSplit_horizontal i j
  let mZ (t : ℝ) (h : t ∈ Ioo (0:ℝ) T) :
      MemLp (fun x => inner ℝ (gradient u (A (x,t))) (A (z,0))) 2 ρ := by
    simp only [eZ]
    exact n (i.succAbove j) t h
  have GZ : Tendsto (fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (mZ t h).toLp
      (fun x => inner ℝ (gradient u (A (x,t))) (A (z,0))) else 0) (𝓝[>] 0) (𝓝 (θ (i.succAbove j))) := by
    refine (hθ (i.succAbove j)).congr ?_
    intro t
    by_cases h : t ∈ Ioo (0:ℝ) T
    · rw [dif_pos h,dif_pos h]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [eZ])
    · rw [dif_neg h,dif_neg h]
  have P := flat_tangential_strong_trace_zero i oU ((contDiffOn_infty.mp us) 1) hB
    isOpen_ball ball_subset_closedBall T0 strip z m mZ (θ (i.succAbove j)) hzero GZ
  have eρ : ρ = (ℒX).restrict O := volume_restrict_closedBall_eq_ball_for_positive cB rB0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  change (⇑(θ (i.succAbove j))) =ᵐ[ρ] (0 : X → ℝ)
  exact cast (congrArg (fun m : Measure X => (⇑(θ (i.succAbove j))) =ᵐ[m] (0 : X → ℝ)) eρ.symm) P

#print axioms canonicalGreen_flattened_trace_bundle
end
end WassersteinHarmonicMapUniqueness
