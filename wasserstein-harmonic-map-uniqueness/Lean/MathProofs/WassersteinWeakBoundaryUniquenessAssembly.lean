import MathProofs.WassersteinKineticAEMinima

/-! The conditional argument also applies to the prescribed weak
phase-boundary functional. Every finite-energy trace competitor has an
admissible velocity and the correct boundary identity; infinite-energy
competitors cannot affect minimality. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))

theorem admissibleVelocity_exists_of_energy_lt_top
    {U : Set X} {κ : Kernel X Y} (h : dirichletEnergy U κ < ⊤) :
    ∃ v : Fin (d+1) → P → Y, AdmissibleVelocity U κ v := by
  by_contra hno
  have absurd : (⊤ : ℝ≥0∞) ≤ dirichletEnergy U κ := by
    apply le_iInf
    intro v
    exact (hno ⟨v.val,v.property⟩).elim
  exact (not_le_of_gt h) absurd

theorem MetricTraceOnBilipPlaques.congr_surface_ae {Ω : Set E}
    {κ : Kernel X Y} {a b : E → ProbabilityMeasure Y}
    (tr : MetricTraceOnBilipPlaques Ω κ a)
    (eq : a =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] b) :
    MetricTraceOnBilipPlaques Ω κ b := by
  intro p pr out
  filter_upwards [tr p pr out,surface_ae_eq_on_bilip_plaque p pr out eq]
    with x ⟨F,pF,eF,lF⟩ hx
  refine ⟨F,pF,eF,?_⟩
  rw [← hx]
  exact lF

theorem weak_boundary_minimum_gives_ae_trace_minimum {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω)
    {K : Set Y} {a : E → ProbabilityMeasure Y}
    (κ : Kernel X Y) [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (tr : MetricTraceOnBilipPlaques Ω κ a)
    (minim : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], 
      (∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), σ x Kᶜ = 0) →
      ∀ (w : Fin (d+1) → P → Y), AdmissibleVelocity (T ⁻¹' Ω) σ w →
      PhaseSameBoundaryFunctional (T ⁻¹' Ω) κ σ v w →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ) :
    ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipAETraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ := by
  intro σ inst hσ
  by_cases he : dirichletEnergy (T ⁻¹' Ω) σ = ⊤
  · rw [he]
    exact le_top
  obtain ⟨w,hw⟩ := admissibleVelocity_exists_of_energy_lt_top (lt_top_iff_ne_top.mpr he)
  exact minim σ hσ.1 w hw (phase_surface_ae_metric_trace_implies_weak_boundary
    oΩ bΩ charts hv hw tr hσ.2 (EventuallyEq.rfl))

theorem weak_boundary_kinetic_uniqueness_of_nontangential_envelope {Ω : Set E}
    (oΩ : IsOpen Ω) (con : IsConnected Ω) (bΩ : Bornology.IsBounded Ω)
    (nΩ : Ωᶜ.Nonempty) (charts : HasRigidLipschitzBoundaryCharts Ω)
    {K : Set Y} (hn : K.Nonempty) (hK : IsCompact K) (cK : Convex ℝ K)
    {a : E → ProbabilityMeasure Y} (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : BilipAETraceClass Ω K a κ)
    (sη : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), η x Kᶜ = 0)
    {v w : Fin (d+1) → P → Y} (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    (traceEq : PhaseSameBoundaryFunctional (T ⁻¹' Ω) κ η v w)
    (mκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), σ x Kᶜ = 0) →
      ∀ (z : Fin (d+1) → P → Y), AdmissibleVelocity (T ⁻¹' Ω) σ z →
      PhaseSameBoundaryFunctional (T ⁻¹' Ω) κ σ v z →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (mη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), σ x Kᶜ = 0) →
      ∀ (z : Fin (d+1) → P → Y), AdmissibleVelocity (T ⁻¹' Ω) σ z →
      PhaseSameBoundaryFunctional (T ⁻¹' Ω) η σ w z →
      dirichletEnergy (T ⁻¹' Ω) η ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (pos : ((μH[(d:ℝ)] : Measure E).restrict (frontier Ω))
      {y | (a y : Measure Y) ≪ volume} ≠ 0)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) (u : E → ℝ)
    (cmp : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω),
      powerEntropy β (κ x) ≤ u (T x) ∧ powerEntropy β (η x) ≤ u (T x))
    (lim : HasSurfaceNontangentialTrace Ω u (fun y ↦ powerEntropy β (a y : Measure Y))) :
    ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), κ x = η x := by
  obtain ⟨b,_,tb⟩ := finite_action_global_transport_trace_on_bilip_plaques oΩ bΩ charts hw hK hn sη
  have eq := phase_boundary_implies_bilip_surface_transport_eq oΩ bΩ charts hv hw traceEq hK hκ.1 sη hκ.2 tb
  have tη : MetricTraceOnBilipPlaques Ω η a := tb.congr_surface_ae eq.symm
  exact kinetic_uniqueness_of_ae_entropy_nontangential_envelope oΩ con bΩ nΩ charts hn hK cK κ η
    hκ ⟨sη,tη⟩ ((dirichletEnergy_le_action hv).trans_lt hv.2.1)
    (weak_boundary_minimum_gives_ae_trace_minimum oΩ bΩ charts κ hv hκ.2 mκ)
    (weak_boundary_minimum_gives_ae_trace_minimum oΩ bΩ charts η hw tη mη)
    pos hβ hβ' u cmp lim

#print axioms admissibleVelocity_exists_of_energy_lt_top
#print axioms MetricTraceOnBilipPlaques.congr_surface_ae
#print axioms weak_boundary_minimum_gives_ae_trace_minimum
#print axioms weak_boundary_kinetic_uniqueness_of_nontangential_envelope
end
end WassersteinHarmonicMapUniqueness
