import MathProofs.WassersteinUniformCollarZeroSlice
import MathProofs.WassersteinCanonicalGreenGradientTrace

/-! The actual canonical Green scalar sections converge strongly to zero
inward along a compact boundary strip. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ
local notation "ℒX" => (volume : Measure X)

set_option maxHeartbeats 1700000 in
theorem canonicalGreen_flattened_scalar_strong_zero {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (p : Ω) (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g)
    {B : Set X} (Bc : IsCompact B) {T : ℝ} (T0 : 0 < T)
    (bd : ∀ x ∈ B, rellichVerticalSplit i (x,g x) ∈ frontier Ω)
    (strip : ∀ z ∈ B ×ˢ Ioo (0:ℝ) T, rellichVerticalSplit i (z.1,z.2+g z.1) ∈ Ω)
    (m : ∀ t ∈ Ioo (0:ℝ) T, MemLp (fun x =>
        canonicalGreenCandidate oΩ κ p (rellichVerticalSplit i (x,t+g x))) 2 ((ℒX).restrict B)) :
    Tendsto (fun t : ℝ => if ht : t ∈ Ioo (0:ℝ) T then (m t ht).toLp
      (fun x => canonicalGreenCandidate oΩ κ p (rellichVerticalSplit i (x,t+g x))) else 0)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  let A := rellichVerticalSplit i
  let ρ := (ℒX).restrict B
  let u := canonicalGreenCandidate oΩ κ p
  let y (x : X) (t : ℝ) := A (x,t+g x)
  let b (x : X) := A (x,g x)
  let F (t : ℝ) : Lp ℝ 2 ρ := if ht : t ∈ Ioo (0:ℝ) T then
    (m t ht).toLp (fun x => u (y x t)) else 0
  change Tendsto F _ _
  haveI : IsFiniteMeasure ρ := ⟨by
    rw [show ρ = (ℒX).restrict B from rfl,Measure.restrict_apply_univ]; exact Bc.measure_lt_top⟩
  have oc : IsCompact (frontier Ω) :=
    bΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have tr : ∀ z ∈ frontier Ω, Tendsto u (𝓝[Ω] z) (𝓝 0) := by
    obtain ⟨_,Gby,_⟩ := canonicalGreenCandidate_dirichlet_properties oΩ bΩ ch R0 sub κ rep p
    intro z hz
    let q (x : E) : Ω := if hx : x ∈ Ω then ⟨x,hx⟩ else p
    have eq : (fun x ↦ (q x:E)) =ᶠ[𝓝[Ω] z] id :=
      (show ∀ᶠ x in 𝓝[Ω] z, x ∈ Ω from self_mem_nhdsWithin).mono fun x hx ↦ by simp [q,hx]
    have idT : Tendsto (id : E → E) (𝓝[Ω] z) (𝓝 z) := nhdsWithin_le_nhds
    exact (Gby ⟨z,hz⟩ q (idT.congr' eq.symm)).congr'
      (eq.mono fun x hx ↦ congrArg u hx)
  refine strong_zero_slice_from_compact_zero_collar oc tr y b
    (norm_nonneg (A (0,1))) F ?_
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) T := Ioo_mem_nhdsGT T0
  filter_upwards [ht] with t ht
  have Ft : F t = (m t ht).toLp (fun x => u (y x t)) := dif_pos ht
  filter_upwards [ae_restrict_mem Bc.isClosed.measurableSet,(m t ht).coeFn_toLp]
    with x hx hf
  have normeq : dist (y x t) (b x) = ‖A (0,1)‖*t := by
    rw [dist_eq_norm]
    have v : y x t - b x = t • A (0,1) := by
      change A (x,t+g x) - A (x,g x) = _
      rw [← A.map_sub,← A.map_smul]
      congr 1
      simp
    rw [v,norm_smul,Real.norm_of_nonneg ht.1.le,mul_comm]
  refine ⟨strip (x,t) ⟨hx,ht⟩,bd x hx,normeq.le,?_⟩
  exact congrArg (fun z : Lp ℝ 2 ρ => z x) Ft |>.trans hf

#print axioms canonicalGreen_flattened_scalar_strong_zero
end
end WassersteinHarmonicMapUniqueness
