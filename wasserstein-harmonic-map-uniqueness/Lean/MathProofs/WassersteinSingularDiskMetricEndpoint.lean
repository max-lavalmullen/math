import MathProofs.WassersteinDiskBoundaryC1
import MathProofs.WassersteinPhaseSurfaceChartConverse
import MathProofs.WassersteinBallRigidCharts
import MathProofs.WassersteinKineticAEMinima

/-! The published unit disk counterexample: actual antipodal laws, a shared
    purely atomic metric trace, interior distinctness, and minimality in the
    same finite-energy metric trace class as the general uniqueness statement. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean 2
local notation "C" => Coord 2
local notation "Ω" => (ball (0:E) 1)
local notation "B" => (closedBall (0:E) 1)
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)

def SingularDiskScalarPair.diskProbabilityTrace (p : SingularDiskScalarPair) (x : E) :
    ProbabilityMeasure C := ⟨p.law false x,inferInstanceAs (IsProbabilityMeasure (antipodalLaw _))⟩

theorem SingularDiskScalarPair.disk_bilip_metric_trace (p : SingularDiskScalarPair) (n : Bool) :
    MetricTraceOnBilipPlaques Ω (antipodalKernel (p.coordAtom n) (p.coordAtom_measurable n))
      p.diskProbabilityTrace := by
  intro P _ out
  refine (ae_restrict_mem P.mB).mono fun x hx => ?_
  let y (t : ℝ) := P.A (x,t+P.g x)
  let z := P.A (x,P.g x)
  have hF : z ∈ frontier Ω := two_sided_boundary_plaque_patch_subset_frontier P out
    (show z ∈ P.patch from ⟨x,hx,rfl⟩)
  refine ⟨fun t => p.law n (y t),fun t => inferInstanceAs (IsProbabilityMeasure (antipodalLaw _)),?_,?_⟩
  · exact Eventually.of_forall fun t => by
      change p.law n (y t) = antipodalKernel (p.coordAtom n) (p.coordAtom_measurable n)
        ((T).symm (y t)) 
      rw [antipodalKernel_apply]
      simp [SingularDiskScalarPair.law,SingularDiskScalarPair.coordAtom]
  · have yy : Tendsto y (𝓝[Ioc 0 P.T] (0:ℝ)) (𝓝 z) := by
      have yc : Continuous y := by
        have eq : y = fun t : ℝ => P.A (x,0) + (t+P.g x) • P.e := funext fun t => P.line x _
        rw [eq]
        fun_prop
      have eq : y 0 = z := by simp [y,z]
      rw [← eq]
      exact yc.continuousAt.continuousWithinAt.tendsto
    have hB : Tendsto y (𝓝[Ioc 0 P.T] (0:ℝ)) (𝓝[B] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨yy,Filter.mem_of_superset self_mem_nhdsWithin
        (fun t ht => ball_subset_closedBall (P.inside x hx t ht))⟩
    exact (p.trace_limit n hF).comp hB

theorem antipodalLaw_not_absolutelyContinuous_volume (a : C) :
    ¬ antipodalLaw a ≪ (volume : Measure C) := by
  intro h
  have h0 : antipodalLaw a {a} = 0 := h (measure_singleton a)
  simp only [antipodalLaw,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply_of_mem (mem_singleton _),
    smul_eq_mul] at h0
  exact (mul_ne_zero (by norm_num : (1/2:ℝ≥0∞) ≠ 0)
    (by positivity)) h0

set_option maxHeartbeats 1700000 in
theorem SingularDiskScalarPair.both_disk_metric_minimize (p : SingularDiskScalarPair) :
    let L (n : Bool) := antipodalKernel (p.coordAtom n) (p.coordAtom_measurable n)
    (∀ n, BilipAETraceClass Ω unitTargetSquare p.diskProbabilityTrace (L n) ∧
      dirichletEnergy D (L n) < ⊤ ∧
      ∀ (κ : Kernel C C) [IsMarkovKernel κ],
        BilipAETraceClass Ω unitTargetSquare p.diskProbabilityTrace κ →
        dirichletEnergy D (L n) ≤ dirichletEnergy D κ) ∧
    (∀ x ∈ D, L false x ≠ L true x) ∧
    (∀ x, ¬ (p.diskProbabilityTrace x : Measure C) ≪ volume) := by
  intro L
  refine ⟨?_,p.two_kinetic_disk_minimizers.2,?_⟩
  · intro n
    have v₀ := (p.admissible_atom_velocity false).1
    have vₙ := (p.admissible_atom_velocity n).1
    refine ⟨⟨Eventually.of_forall (p.antipodal_supported n),p.disk_bilip_metric_trace n⟩,
      (dirichletEnergy_le_action vₙ).trans_lt vₙ.2.1,?_⟩
    intro κ _ hκ
    by_cases ht : dirichletEnergy D κ = ⊤
    · rw [ht]; exact le_top
    have hv' : ∃ v : Fin 2 → Phase 2 2 → C, AdmissibleVelocity D κ v := by
      by_contra no
      have HH : (⊤ : ℝ≥0∞) ≤ dirichletEnergy D κ := by
        apply le_iInf
        intro v
        exact (no ⟨v.val,v.property⟩).elim
      exact ht (top_le_iff.mp HH)
    obtain ⟨v,hv⟩ := hv'
    have ep := phase_surface_ae_metric_trace_implies_weak_boundary Metric.isOpen_ball
      Metric.isBounded_ball (metric_ball_hasRigidLipschitzBoundaryCharts (0:E) (by norm_num))
      hv v₀ hκ.2 (p.disk_bilip_metric_trace false) (EventuallyEq.rfl (f := p.diskProbabilityTrace))
    apply p.both_kinetic_minimize_same_boundary hv hκ.1 _ n
    intro i A As Ac
    have eqq := ep i A As Ac
    simpa only [diskBoundaryFunctional,phaseBoundaryFunctional,← map_add,
      Prod.mk_add_mk,add_zero,zero_add] using eqq
  · intro x
    exact antipodalLaw_not_absolutelyContinuous_volume _

theorem published_singular_disk_metric_counterexample :
    ∃ p : SingularDiskScalarPair,
      let L (n : Bool) := antipodalKernel (p.coordAtom n) (p.coordAtom_measurable n)
      (∀ n, BilipAETraceClass Ω unitTargetSquare p.diskProbabilityTrace (L n) ∧
        dirichletEnergy D (L n) < ⊤ ∧
        ∀ (κ : Kernel C C) [IsMarkovKernel κ],
          BilipAETraceClass Ω unitTargetSquare p.diskProbabilityTrace κ →
          dirichletEnergy D (L n) ≤ dirichletEnergy D κ) ∧
      (∀ x ∈ D, L false x ≠ L true x) ∧
      (∀ x, ¬ (p.diskProbabilityTrace x : Measure C) ≪ volume) := by
  obtain ⟨p⟩ := singular_disk_scalar_pair_exists
  exact ⟨p,p.both_disk_metric_minimize⟩

#print axioms SingularDiskScalarPair.disk_bilip_metric_trace
#print axioms published_singular_disk_metric_counterexample
end
end WassersteinHarmonicMapUniqueness
