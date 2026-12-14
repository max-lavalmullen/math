import MathProofs.WassersteinBilipApproach
import MathProofs.WassersteinBilipUniquenessAssembly

/-! The uniqueness mechanism uses only a nontangential limit of the common
scalar comparison function. This file discharges the geometric reduction
from the actual graph charts to nontangential approach regions, not the
harmonic-measure convergence or entropy comparison theorem itself. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "Z" => (Fin d → ℝ)
local notation "T" => (phaseCoordinatesToEuclidean (d+1))

def HasSurfaceNontangentialTrace (Ω : Set E) (u v : E → ℝ) : Prop :=
  ∀ᵐ y ∂(μH[(d:ℝ)] : Measure E).restrict (frontier Ω),
    ∀ M > 0, Tendsto u (𝓝[inwardApproachRegion Ω y M] y) (𝓝 (v y))

/-- On the interior, the distance to the complement equals the distance
to the frontier. This allows the classical strict cones defined with
boundary distance to be used without changing the checked endpoint. -/
theorem infDist_frontier_eq_compl_of_mem {Ω : Set E}
    (oΩ : IsOpen Ω) (ne : Ωᶜ.Nonempty) {z : E} (hz : z ∈ Ω) :
    Metric.infDist z (frontier Ω) = Metric.infDist z Ωᶜ := by
  have nf : (frontier Ω).Nonempty := by
    obtain ⟨y,hy,_⟩ := frontier_witness_of_infDist_compl_lt oΩ ne hz
      (r:=Metric.infDist z Ωᶜ+1) (add_pos_of_nonneg_of_pos Metric.infDist_nonneg zero_lt_one)
      (lt_add_of_pos_right _ zero_lt_one)
    exact ⟨y,hy⟩
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨y,hy,dy⟩ := frontier_witness_of_infDist_compl_lt oΩ ne hz
      (Metric.infDist_nonneg.trans_lt hr) hr
    exact (Metric.infDist_le_dist_of_mem hy).trans_lt dy
  · apply Metric.infDist_le_infDist_of_subset _ nf
    intro y hy
    rw [oΩ.frontier_eq] at hy
    exact hy.2

theorem surface_nontangential_trace_of_strict_boundary_cones {Ω : Set E}
    (oΩ : IsOpen Ω) (ne : Ωᶜ.Nonempty) {u v : E → ℝ}
    (lim : ∀ᵐ y ∂(μH[(d:ℝ)] : Measure E).restrict (frontier Ω),
      ∀ M > 1, Tendsto u (𝓝[{z ∈ Ω | dist z y < M * Metric.infDist z (frontier Ω)}] y) (𝓝 (v y))) :
    HasSurfaceNontangentialTrace Ω u v := by
  filter_upwards [lim] with y hy
  intro M hM
  apply (hy (M+1) (by linarith)).mono_left
  apply nhdsWithin_mono
  intro z hz
  refine ⟨hz.1,?_⟩
  rw [infDist_frontier_eq_compl_of_mem oΩ ne hz.1]
  have zpos : 0 < Metric.infDist z Ωᶜ :=
    (oΩ.isClosed_compl.notMem_iff_infDist_pos ne).mp (by simpa using hz.1)
  exact hz.2.trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) zpos)

theorem plaqueRay_tendsto_nontangential {Ω : Set E} (p : InwardBoundaryPlaque Ω)
    {M : ℝ} {x : Z} (hs : ∀ t ∈ Ioc 0 p.T, plaqueRay p x t ∈ inwardApproachRegion Ω (plaqueFoot p x) M) :
    Tendsto (plaqueRay p x) (𝓝[Ioc 0 p.T] 0) (𝓝[inwardApproachRegion Ω (plaqueFoot p x) M] (plaqueFoot p x)) := by
  have cont : Continuous (plaqueRay p x) := by
    have E0 : plaqueRay p x = (fun t : ℝ ↦ p.A (x,0)+(t+p.g x) • p.e) :=
      funext (fun t ↦ p.line x (t+p.g x))
    rw [E0]
    exact continuous_const.add ((continuous_id.add continuous_const).smul continuous_const)
  have ctr : Tendsto (plaqueRay p x) (𝓝 0) (𝓝 (plaqueFoot p x)) := by
    have L : Tendsto (plaqueRay p x) (𝓝 (0:ℝ)) (𝓝 (plaqueRay p x 0)) :=
      cont.continuousAt
    have ee : plaqueRay p x 0 = plaqueFoot p x := by simp only [plaqueRay,plaqueFoot,zero_add]
    rwa [ee] at L
  have ev : ∀ᶠ t in 𝓝[Ioc 0 p.T] (0:ℝ), t ∈ Ioc (0:ℝ) p.T := self_mem_nhdsWithin
  exact tendsto_nhdsWithin_iff.mpr
    ⟨ctr.mono_left nhdsWithin_le_nhds,ev.mono fun t ht ↦ hs t ht⟩

theorem plaqueRay_scalar_limit_of_surface_nontangential {Ω : Set E} {u v : E → ℝ}
    (lim : HasSurfaceNontangentialTrace Ω u v) (p : InwardBoundaryPlaque Ω)
    (pr : HasLipschitzFaceProjection p) (ap : PlaqueHasUniformApproach p)
    (ext : ∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) :
    ∀ᵐ x ∂(volume : Measure Z).restrict p.B,
      Tendsto (fun t ↦ u (plaqueRay p x t)) (𝓝[Ioc 0 p.T] 0) (𝓝 (v (plaqueFoot p x))) := by
  let Pred (y : E) := ∀ M > 0, Tendsto u (𝓝[inwardApproachRegion Ω y M] y) (𝓝 (v y))
  have H : Pred =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] (fun _ ↦ True) :=
    lim.mono (fun _ hh ↦ propext ⟨fun _ ↦ trivial,fun _ ↦ hh⟩)
  have one := surface_ae_eq_on_bilip_plaque p pr ext H
  obtain ⟨M,M0,app⟩ := ap
  filter_upwards [one,ae_restrict_mem (μ:=(volume : Measure Z)) p.mB] with x h xB
  have nx : Pred (plaqueFoot p x) := by
    change Pred (plaqueFoot p x) = True at h
    rw [h]
    trivial
  exact (nx M M0).comp (plaqueRay_tendsto_nontangential p (app x xB))

theorem kinetic_uniqueness_of_entropy_nontangential_envelope {Ω : Set E}
    (oΩ : IsOpen Ω) (con : IsConnected Ω) (bΩ : Bornology.IsBounded Ω)
    (nΩ : Ωᶜ.Nonempty) (charts : HasRigidLipschitzBoundaryCharts Ω)
    {K : Set Y} (hn : K.Nonempty) (hK : IsCompact K) (cK : Convex ℝ K)
    {a : E → ProbabilityMeasure Y} (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : BilipTraceClass Ω K a κ) (hη : BilipTraceClass Ω K a η)
    (finE : dirichletEnergy (T ⁻¹' Ω) κ < ⊤)
    (mκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipTraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (mη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipTraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) η ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (pos : ((μH[(d:ℝ)] : Measure E).restrict (frontier Ω))
      {y | (a y : Measure Y) ≪ volume} ≠ 0)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) (u : E → ℝ)
    (cmp : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω),
      powerEntropy β (κ x) ≤ u (T x) ∧ powerEntropy β (η x) ≤ u (T x))
    (lim : HasSurfaceNontangentialTrace Ω u (fun y ↦ powerEntropy β (a y : Measure Y))) :
    ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), κ x = η x := by
  obtain ⟨p,S,pr,ext,cov,ap⟩ := finite_rigid_bilip_approach_cover oΩ bΩ nΩ charts
  exact kinetic_uniqueness_of_atlas_entropy_envelope oΩ con bΩ p S pr ext cov hn hK cK
    κ η hκ hη finE mκ mη pos hβ hβ' u cmp
    (fun j hj ↦ plaqueRay_scalar_limit_of_surface_nontangential lim (p j) (pr j hj) (ap j hj) (ext j hj))

#print axioms infDist_frontier_eq_compl_of_mem
#print axioms surface_nontangential_trace_of_strict_boundary_cones
#print axioms plaqueRay_tendsto_nontangential
#print axioms plaqueRay_scalar_limit_of_surface_nontangential
#print axioms kinetic_uniqueness_of_entropy_nontangential_envelope
end
end WassersteinHarmonicMapUniqueness
