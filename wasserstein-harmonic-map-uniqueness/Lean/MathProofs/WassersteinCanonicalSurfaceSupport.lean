import MathProofs.WassersteinCanonicalExteriorGeometric
import MathProofs.WassersteinLipschitzSurfaceFinite
import MathProofs.WassersteinCanonicalKernelTransfer
import MathProofs.WassersteinCapL2Transfer
import MathProofs.WassersteinCanonicalConePoleComparison

/-! Canonical harmonic measures give positive mass to every genuine
surface cap. Local L² representations on a cap cover imply global
absolute continuity, without assuming it first. -/
open Set Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem ambientHarmonicFiber_supported_frontier {Ω : Set E} (κ : Kernel Ω (frontier Ω))
    (p : Ω) : ambientHarmonicFiber κ p (frontier Ω)ᶜ = 0 := by
  unfold ambientHarmonicFiber
  rw [Measure.map_apply measurable_subtype_coe isClosed_frontier.measurableSet.compl]
  have e : (Subtype.val : frontier Ω → E) ⁻¹' (frontier Ω)ᶜ = ∅ := by
    ext x
    simp [x.property]
  rw [e,measure_empty]

theorem canonical_rigid_surface_cap_mass_pos {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (con : IsPreconnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {B : ℝ} (B0 : 0 ≤ B) (sub : Ω ⊆ closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (p : Ω) {y : E} (hy : y ∈ frontier Ω) {r : ℝ} (r0 : 0 < r) :
    0 < (ambientHarmonicFiber κ p).real (closedBall y r) := by
  obtain ⟨ρ,hρ,s₀,s0,decay⟩ := canonical_rigid_exterior_geometric_decay oΩ bΩ ch B0 sub κ rep
  let s := min s₀ r / 2
  have sp : 0 < s := half_pos (lt_min s0 r0)
  have ss : s < s₀ := by dsimp [s]; linarith [min_le_left s₀ r]
  have sr : s ≤ r := by dsimp [s]; linarith [min_le_right s₀ r]
  obtain ⟨z,hz,dz⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hy)
    (s/(2*8^1)) (by positivity)
  let x : Ω := ⟨z,hz⟩
  have h : (ambientHarmonicFiber κ x).real (closedBall y s)ᶜ ≤ ρ := by
    simpa only [pow_one] using
      decay y hy s ⟨sp,ss⟩ 1 x (by have d := dz.le; rwa [dist_comm] at d)
  let μ := ambientHarmonicFiber κ x
  let ν := ambientHarmonicFiber κ p
  letI : IsProbabilityMeasure μ := ambientHarmonicFiber_probability κ x
  letI : IsProbabilityMeasure ν := ambientHarmonicFiber_probability κ p
  have hf : ν (closedBall y r) ≠ ⊤ := measure_ne_top _ _
  apply ENNReal.toReal_pos_iff.mpr
  refine ⟨pos_iff_ne_zero.mpr ?_,lt_top_iff_ne_top.mpr hf⟩
  intro hz
  have x0 : μ (closedBall y s) = 0 := measure_mono_null (closedBall_subset_closedBall sr)
    (ambient_canonical_harmonic_pole_ac oΩ con B0 sub κ rep x p hz)
  have whole : μ (closedBall y s)ᶜ = 1 := by
    rw [measure_compl isClosed_closedBall.measurableSet (measure_ne_top _ _),measure_univ,x0,tsub_zero]
  change (μ (closedBall y s)ᶜ).toReal ≤ ρ at h
  rw [whole,ENNReal.toReal_one] at h
  exact not_le_of_gt hρ.2 h

theorem canonical_rigid_cap_uniform_positive_at_nearby_pole {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {B : ℝ} (B0 : 0 ≤ B) (sub : Ω ⊆ closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    {η : ℝ} (η0 : 0 < η) :
    ∃ c > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ z : Ω, dist (z:E) y ≤ r → η*r ≤ infDist (z:E) Ωᶜ →
        c ≤ (ambientHarmonicFiber κ z).real (closedBall y r) := by
  obtain ⟨θ,θ0,R,R0,geo⟩ := bounded_rigid_uniform_interior_corkscrew oΩ bΩ ch
  obtain ⟨ρ,hρ,P,P0,decay⟩ := canonical_rigid_exterior_geometric_decay oΩ bΩ ch B0 sub κ rep
  let η' := min η (θ/2)
  have η'0 := lt_min η0 (half_pos θ0)
  obtain ⟨N,N0,S,S0,cmp⟩ :=
    canonical_rigid_comparable_interior_poles oΩ bΩ ch B0 sub κ rep η'0
  let r₀ := min R (min P S)
  have r0 : 0 < r₀ := lt_min R0 (lt_min P0 S0)
  refine ⟨(1-ρ)/N,div_pos (sub_pos.mpr hρ.2) N0,r₀,r0,?_⟩
  intro y hy r hr z zy zd
  have rR : r < R := hr.2.trans_le (min_le_left _ _)
  have rP : r < P := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rS : r < S := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨w,wΩ,wy,wd⟩ := interiorCorkscrew_depth ne θ0 (geo y hy)
    ⟨half_pos hr.1,by linarith [hr.1]⟩
  let x : Ω := ⟨w,wΩ⟩
  have nt : dist (x:E) y ≤ r/(2*8^1) := by
    change dist w y ≤ r/(2*8^1)
    norm_num
    linarith only [wy]
  have far := decay y hy r ⟨hr.1,rP⟩ 1 x nt
  rw [pow_one] at far
  let μ := ambientHarmonicFiber κ x
  letI : IsProbabilityMeasure μ := ambientHarmonicFiber_probability κ x
  have mass : 1-ρ ≤ μ.real (closedBall y r) := by
    change μ.real (closedBall y r)ᶜ ≤ ρ at far
    rwa [measureReal_compl isClosed_closedBall.measurableSet,measureReal_def,measure_univ,
      ENNReal.toReal_one,sub_le_comm] at far
  have rx : dist (x:E) y ≤ r := by change dist w y ≤ r; linarith [wy,hr.1]
  have dx : η'*r ≤ infDist (x:E) Ωᶜ := by
    calc
      _ ≤ (θ/2)*r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.1.le
      _ = θ*(r/2) := by ring
      _ ≤ _ := wd
  have dz : η'*r ≤ infDist (z:E) Ωᶜ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.1.le).trans zd
  let D := closedBall y r
  have Dm : MeasurableSet D := isClosed_closedBall.measurableSet
  have Borel := (measurable_subtype_coe : Measurable (Subtype.val : frontier Ω → E)) Dm
  have compare := cmp y hy r ⟨hr.1,rS⟩ x z rx zy dx dz (Subtype.val ⁻¹' D) Borel
  have eq (u : Ω) : (κ u).real (Subtype.val ⁻¹' D) = (ambientHarmonicFiber κ u).real D := by
    unfold Measure.real ambientHarmonicFiber
    rw [Measure.map_apply measurable_subtype_coe Dm]
  rw [eq x,eq z] at compare
  exact (div_le_iff₀ N0).mpr (by simpa only [mul_comm] using mass.trans compare)

def LocalSurfaceDensityOnCaps {Ω : Set E} (μ : Measure E) : Prop :=
  ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
    ∃ k : E → ℝ, MemLp k 2 ((sourceSurface Ω).restrict (closedBall y r)) ∧
      ∀ J, MeasurableSet J → J ⊆ closedBall y r → μ.real J = ∫ x in J, k x ∂sourceSurface Ω

theorem ambientHarmonicFiber_ac_of_local_surface_density {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty) (ch : HasRigidLipschitzBoundaryCharts Ω)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (p : Ω)
    (density : LocalSurfaceDensityOnCaps (Ω:=Ω) (ambientHarmonicFiber κ p)) :
    ambientHarmonicFiber κ p ≪ sourceSurface Ω := by
  classical
  let σ := sourceSurface Ω
  let μ := ambientHarmonicFiber κ p
  letI : IsProbabilityMeasure μ := ambientHarmonicFiber_probability κ p
  letI : IsFiniteMeasure σ := sourceSurface_finite_of_rigid_lipschitz oΩ bΩ ne ch
  obtain ⟨r₀,r0,h⟩ := density
  let r := r₀/2
  have rp : 0 < r := half_pos r0
  have rr : r ∈ Ioo (0:ℝ) r₀ := ⟨rp,half_lt_self r0⟩
  have cmp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  let V (y : frontier Ω) := ball (y:E) r
  have cover : frontier Ω ⊆ ⋃ y : frontier Ω, V y :=
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self rp⟩
  obtain ⟨s,hs⟩ := cmp.elim_finite_subcover V (fun _ ↦ isOpen_ball) cover
  let D (j : s) := closedBall ((j.1:frontier Ω):E) r
  have cov : frontier Ω ⊆ ⋃ j : s, D j := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨js,jy⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j,js⟩,ball_subset_closedBall jy⟩
  refine finite_measure_ac_of_local_sqrt_density isClosed_frontier.measurableSet
    (ambientHarmonicFiber_supported_frontier κ p) D (fun _ ↦ isClosed_closedBall.measurableSet)
    cov ?_
  intro j
  obtain ⟨k,hk,rep⟩ := h ((j.1:frontier Ω):E) j.1.property r rr
  refine ⟨‖hk.toLp k‖,?_⟩
  intro J Jm JD
  rw [rep J Jm JD,mul_comm]
  exact cap_integral_le_sqrt_measure Jm JD hk

#print axioms ambientHarmonicFiber_supported_frontier
#print axioms canonical_rigid_surface_cap_mass_pos
#print axioms canonical_rigid_cap_uniform_positive_at_nearby_pole
#print axioms ambientHarmonicFiber_ac_of_local_surface_density
end
end WassersteinHarmonicMapUniqueness
