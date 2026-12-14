import MathProofs.WassersteinOpenCapAnalyticBridge
import MathProofs.WassersteinSmallSetUniqueness

/-! Assembly of Lipschitz uniqueness from classical fixed-pole reverse
Hölder and boundary change-of-pole estimates. The classical estimates
are explicit hypotheses; geometry, comparison between nearby poles,
far-cap decay, and analytic transfer are all proved separately. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1800000 in
theorem canonical_cap_small_set_control_of_classical_inputs {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (con : IsPreconnected Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {B : ℝ} (B0 : 0 ≤ B) (sub : Ω ⊆ closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (p : Ω) (rh : FixedPoleSurfaceL2ReverseHolder (Ω:=Ω) (ambientHarmonicFiber κ p))
    (cp : CorkscrewFixedPoleUpperComparison κ p) :
    NontangentialCapSmallSetControl κ := by
  let σ := sourceSurface Ω
  letI : IsFiniteMeasure σ := sourceSurface_finite_of_rigid_lipschitz oΩ bΩ ne ch
  apply nontangential_cap_small_set_of_power_control
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  intro M M0 A A0
  let A' := max 1 A
  have a1 : 1 ≤ A' := le_max_left _ _
  have leA : A ≤ A' := le_max_right _ _
  have a0 := zero_lt_one.trans_le a1
  obtain ⟨_,C,C0,R,R0,h⟩ := canonical_rigid_moving_cap_power_of_change_of_pole_and_reverse_holder
    oΩ bΩ ne con ch B0 sub κ rep p rh cp a1 M0
  obtain ⟨c,c0,_,_,S,S0,reg⟩ := bounded_rigid_sourceSurface_cap_scale oΩ bΩ ch
  have yout : y ∉ Ω := by
    have q : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
    exact q.2
  have ltend (a : ℝ) :
      Tendsto (fun x : E ↦ a*dist x y) (𝓝[inwardApproachRegion Ω y M] y) (𝓝 0) := by
    have ct : Continuous (fun x : E ↦ a*dist x y) := continuous_const.mul (continuous_id.dist continuous_const)
    simpa only [dist_self,mul_zero] using (ct.continuousAt (x:=y)).mono_left
      (nhdsWithin_le_nhds (s:=inwardApproachRegion Ω y M))
  refine ⟨C,(1/2:ℝ),by norm_num,?_⟩
  filter_upwards [self_mem_nhdsWithin,(ltend A').eventually (Iio_mem_nhds R0),
    (ltend A).eventually (Iio_mem_nhds S0)] with x hx xR xS
  have hxΩ : x ∈ Ω := hx.1
  have dx0 : 0 < dist x y := dist_pos.mpr (fun e ↦ yout (e ▸ hxΩ))
  have caps : nontangentialCap y x A ⊆ nontangentialCap y x A' :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right leA dx0.le)
  have origPos : 0 < σ.real (nontangentialCap y x A) :=
    (mul_pos c0 (pow_pos (mul_pos A0 dx0) _)).trans_le
      (reg y hy (A*dist x y) ⟨mul_pos A0 dx0,xS⟩).1
  intro J Jm JD
  have den : σ.real (nontangentialCap y x A) ≤ σ.real (nontangentialCap y x A') :=
    measureReal_mono caps
  have ratio : σ.real J / σ.real (nontangentialCap y x A') ≤
      σ.real J / σ.real (nontangentialCap y x A) :=
    div_le_div_of_nonneg_left measureReal_nonneg origPos den
  have ham := h y hy ⟨x,hxΩ⟩ hx.2 xR J Jm (JD.trans caps)
  rw [extendedAmbientHarmonicFiber,dif_pos hxΩ]
  exact ham.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg measureReal_nonneg (origPos.le.trans den)) ratio (by norm_num)) C0.le)

variable {q : ℕ} {K : Set (Coord q)}
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "Ent" => confinedPowerEnergy (K:=K) (confinedManuscriptβ q)
local notation "V" => Fin (d+1) → Phase (d+1) q → Y

theorem actual_poisson_weak_boundary_uniqueness_of_dahlberg_inputs {Ω : Set X} (oΩ : IsOpen Ω)
    (con : IsConnected (euclidSourceDomain Ω))
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (neqΩ : (euclidSourceDomain Ω)ᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {R : ℝ} (r0 : 0 ≤ R) (sub : euclidSourceDomain Ω ⊆ Metric.closedBall 0 R)
    (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : V} (hv : AdmissibleVelocity Ω κ v) (hw : AdmissibleVelocity Ω η w)
    {g : E → P} (mg : Measurable g)
    (trκ : BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) κ)
    (sη : ∀ᵐ x ∂(volume : Measure X).restrict Ω, η x Kᶜ = 0)
    (traceEq : PhaseSameBoundaryFunctional Ω κ η v w)
    (minκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict Ω, σ x Kᶜ = 0) →
      ∀ z : V, AdmissibleVelocity Ω σ z → PhaseSameBoundaryFunctional Ω κ σ v z →
        dirichletEnergy Ω κ ≤ dirichletEnergy Ω σ)
    (minη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict Ω, σ x Kᶜ = 0) →
      ∀ z : V, AdmissibleVelocity Ω σ z → PhaseSameBoundaryFunctional Ω η σ w z →
        dirichletEnergy Ω η ≤ dirichletEnergy Ω σ)
    (pos : sourceSurface (euclidSourceDomain Ω) {x | confinedLaw (g x) ≪ volume} ≠ 0)
    {harmK : Kernel (euclidSourceDomain Ω) (frontier (euclidSourceDomain Ω))} [IsMarkovKernel harmK]
    (rep : CanonicalWeakLiftKernel harmK)
    (p : euclidSourceDomain Ω)
    (rh : FixedPoleSurfaceL2ReverseHolder (Ω:=euclidSourceDomain Ω) (ambientHarmonicFiber harmK p))
    (cp : CorkscrewFixedPoleUpperComparison harmK p) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  have oD := euclidSourceDomain_open oΩ
  have acp := ambientHarmonicFiber_ac_of_local_surface_density oD bΩ neqΩ ch harmK p rh.local_density
  have loc := canonical_cap_small_set_control_of_classical_inputs oD bΩ neqΩ con.isPreconnected
    ch r0 sub harmK rep p rh cp
  exact actual_poisson_weak_boundary_uniqueness_of_local_small_set oΩ con bΩ neqΩ ch
    r0 sub hq hK neK cK κ η hv hw mg trκ sη traceEq minκ minη pos rep p acp loc

#print axioms canonical_cap_small_set_control_of_classical_inputs
#print axioms actual_poisson_weak_boundary_uniqueness_of_dahlberg_inputs
end
end WassersteinHarmonicMapUniqueness
