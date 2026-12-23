import MathProofs.WassersteinTransportBoundaryEquivalence
import MathProofs.WassersteinGaussianLabelFlatConnected
import MathProofs.WassersteinCommonVelocity

/-! The true compact-source label statistic is constant for two
minimizers with a shared intrinsic chart trace. The minimization
hypothesis is on the actual kernels and the same boundary data. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))

def BilipTraceClass (Ω : Set E) (K : Set Y) (a : E → ProbabilityMeasure Y) (κ : Kernel X Y) : Prop :=
  (∀ x, κ x Kᶜ = 0) ∧ MetricTraceOnBilipPlaques Ω κ a

theorem bilip_trace_class_equal_kernel {Ω : Set E} {K : Set Y} {a : E → ProbabilityMeasure Y}
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : BilipTraceClass Ω K a κ) (hη : BilipTraceClass Ω K a η) :
    BilipTraceClass Ω K a (equalKernel κ η) := by
  refine ⟨fun x ↦ ?_,bilip_metric_trace_of_equal_kernel hκ.2 hη.2⟩
  simp [equalKernel_apply,equalMixture,halfLaw,Measure.add_apply,Measure.smul_apply,hκ.1 x,hη.1 x]

theorem interior_minimum_of_bilip_trace_minimum {Ω : Set E} (oΩ : IsOpen Ω)
    {K : Set Y} {a : E → ProbabilityMeasure Y} {κ : Kernel X Y} [IsMarkovKernel κ]
    (hκ : BilipTraceClass Ω K a κ)
    (hm : ∀ (η : Kernel X Y) [IsMarkovKernel η], BilipTraceClass Ω K a η →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) η) :
    InteriorKineticMinimum (T ⁻¹' Ω) K κ := by
  intro η mη sη ⟨C,cC,sC,eC⟩
  letI : IsMarkovKernel η := mη
  exact hm η ⟨sη,bilip_metric_trace_preserved_by_compact_interior_change oΩ hκ.2 cC sC eC⟩

theorem raw_source_label_constant_of_bilip_trace_minima {Ω : Set E}
    (oΩ : IsOpen Ω) (con : IsConnected Ω) (bΩ : Bornology.IsBounded Ω)
    {K : Set Y} (hn : K.Nonempty) (hK : IsCompact K) (cK : Convex ℝ K)
    {a : E → ProbabilityMeasure Y} (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : BilipTraceClass Ω K a κ) (hη : BilipTraceClass Ω K a η)
    (finE : dirichletEnergy (T ⁻¹' Ω) κ < ⊤)
    (mκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipTraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (mη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipTraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) η ≤ dirichletEnergy (T ⁻¹' Ω) σ) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), rawSourceLabelStatistic κ η x = c := by
  let U := T ⁻¹' Ω
  have eU : U = (T).symm '' Ω := by
    ext x
    constructor
    · intro hx
      exact ⟨T x,hx,(T).symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change T ((T).symm y) ∈ Ω
      simpa only [(T).apply_symm_apply] using hy
  have oU : IsOpen U := oΩ.preimage (T).continuous
  have conU : IsConnected U := by
    rw [eU]
    exact con.image (T).symm (T).symm.continuous.continuousOn
  have bU : Bornology.IsBounded U := by
    rw [eU]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  have fin : volume U < ⊤ := bU.measure_lt_top
  haveI := phaseFinite U κ fin
  haveI := phaseFinite U (equalKernel κ η) fin
  have mix := bilip_trace_class_equal_kernel hκ hη
  have hEq : dirichletEnergy U κ = dirichletEnergy U η :=
    le_antisymm (mκ η hη) (mη κ hκ)
  have hmin : dirichletEnergy U κ ≤ dirichletEnergy U (equalKernel κ η) :=
    mκ (equalKernel κ η) mix
  obtain ⟨v,mv,hm,hv,_,kv,_,_⟩ := commonVelocity_of_equalKernel_minimum fin finE hEq hmin
  have eqE : dirichletEnergy U (equalKernel κ η) = dirichletEnergy U κ :=
    le_antisymm ((dirichletEnergy_le_action hm).trans_eq kv) hmin
  have hMin : InteriorKineticMinimum U K (equalKernel κ η) :=
    interior_minimum_of_bilip_trace_minimum oΩ mix
      (fun σ _ hs ↦ eqE.trans_le (mκ σ hs))
  exact rawSourceLabelStatistic_ae_constant oU conU κ η hn hK cK mix.1 hκ.1 hMin hv hm
    (kv.trans eqE.symm) mv

#print axioms bilip_trace_class_equal_kernel
#print axioms interior_minimum_of_bilip_trace_minimum
#print axioms raw_source_label_constant_of_bilip_trace_minima
end
end WassersteinHarmonicMapUniqueness
