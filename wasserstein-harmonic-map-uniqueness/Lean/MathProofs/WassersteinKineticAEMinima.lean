import MathProofs.WassersteinNonTangentialUniqueness
import MathProofs.WassersteinKineticRepresentative

/-! Remove pointwise-support assumptions on a chosen version of the interior
kernel. Kinetic energy, metric trace, minimality, and the comparison
hypothesis all transport under equality almost everywhere in the source. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))

theorem bilip_metric_trace_congr_kernel_ae {Ω : Set E} (oΩ : IsOpen Ω)
    {κ η : Kernel X Y} {a : E → ProbabilityMeasure Y}
    (eq : κ =ᵐ[(volume : Measure X).restrict (T ⁻¹' Ω)] η) :
    MetricTraceOnBilipPlaques Ω κ a ↔ MetricTraceOnBilipPlaques Ω η a := by
  have tr {f g : Kernel X Y} (e : f =ᵐ[(volume : Measure X).restrict (T ⁻¹' Ω)] g)
      (h : MetricTraceOnBilipPlaques Ω f a) : MetricTraceOnBilipPlaques Ω g a := by
    intro p hp out
    filter_upwards [h p hp out,inward_plaque_phase_aeforall oΩ p e]
      with x ⟨F,pF,eF,lF⟩ es
    exact ⟨F,pF,eF.trans es,lF⟩
  exact ⟨tr eq,tr eq.symm⟩

def BilipAETraceClass (Ω : Set E) (K : Set Y) (a : E → ProbabilityMeasure Y) (κ : Kernel X Y) : Prop :=
  (∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), κ x Kᶜ = 0) ∧ MetricTraceOnBilipPlaques Ω κ a

theorem kinetic_uniqueness_of_ae_entropy_nontangential_envelope {Ω : Set E}
    (oΩ : IsOpen Ω) (con : IsConnected Ω) (bΩ : Bornology.IsBounded Ω)
    (nΩ : Ωᶜ.Nonempty) (charts : HasRigidLipschitzBoundaryCharts Ω)
    {K : Set Y} (hn : K.Nonempty) (hK : IsCompact K) (cK : Convex ℝ K)
    {a : E → ProbabilityMeasure Y} (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : BilipAETraceClass Ω K a κ) (hη : BilipAETraceClass Ω K a η)
    (finE : dirichletEnergy (T ⁻¹' Ω) κ < ⊤)
    (mκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipAETraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (mη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipAETraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) η ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (pos : ((μH[(d:ℝ)] : Measure E).restrict (frontier Ω))
      {y | (a y : Measure Y) ≪ volume} ≠ 0)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) (u : E → ℝ)
    (cmp : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω),
      powerEntropy β (κ x) ≤ u (T x) ∧ powerEntropy β (η x) ≤ u (T x))
    (lim : HasSurfaceNontangentialTrace Ω u (fun y ↦ powerEntropy β (a y : Measure Y))) :
    ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), κ x = η x := by
  obtain ⟨y,hY⟩ := hn
  obtain ⟨κ',mk,ek,sk⟩ := kernel_supported_representative κ hK.measurableSet hY hκ.1
  obtain ⟨η',me,ee,se⟩ := kernel_supported_representative η hK.measurableSet hY hη.1
  letI := mk
  letI := me
  have dk := dirichletEnergy_congr_kernel_ae ek
  have de := dirichletEnergy_congr_kernel_ae ee
  have K' : BilipTraceClass Ω K a κ' := ⟨sk,(bilip_metric_trace_congr_kernel_ae oΩ ek).mpr hκ.2⟩
  have E' : BilipTraceClass Ω K a η' := ⟨se,(bilip_metric_trace_congr_kernel_ae oΩ ee).mpr hη.2⟩
  have cmp' : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω),
      powerEntropy β (κ' x) ≤ u (T x) ∧ powerEntropy β (η' x) ≤ u (T x) := by
    filter_upwards [cmp,ek,ee] with x hx ex ey
    rwa [ex,ey]
  have h := kinetic_uniqueness_of_entropy_nontangential_envelope oΩ con bΩ nΩ charts ⟨y,hY⟩ hK cK
    κ' η' K' E' (dk.trans_lt finE)
    (fun σ _ s ↦ dk.le.trans (mκ σ ⟨ae_of_all _ s.1,s.2⟩))
    (fun σ _ s ↦ de.le.trans (mη σ ⟨ae_of_all _ s.1,s.2⟩))
    pos hβ hβ' u cmp' lim
  have hEq : κ' =ᵐ[(volume : Measure X).restrict (T ⁻¹' Ω)] η' := h
  exact Filter.EventuallyEq.trans ek.symm (Filter.EventuallyEq.trans hEq ee)

#print axioms bilip_metric_trace_congr_kernel_ae
#print axioms kinetic_uniqueness_of_ae_entropy_nontangential_envelope
end
end WassersteinHarmonicMapUniqueness
