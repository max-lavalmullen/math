import MathProofs.OrderValueTwoSure.TwoSureStrict
import MathProofs.OrderValueFourBernoulli.EqualFourMixedLimitWitness
import MathProofs.OrderValueExactTransfer
namespace TwoSureSharp
open OrderValue Filter Set MeasureTheory
open scoped Topology
noncomputable section

def finiteRatios : Set ℝ := {r | ∃ (n m : ℕ) (X : Law n) (Y : Law m),
  mu X=1 ∧ mu Y=1 ∧ r=h4F (stop X) (stop Y) sure sure/r4F (stop X) (stop Y) sure sure}

private theorem mixed_sure_eq : stop counterZ=sure := by
  funext t; exact eq4_counter_stop t

theorem two_sure_limit : Tendsto (fun n=>h4F (stop mixedLimitB) (stop (mixedLimitLaw n)) sure sure /
    r4F (stop mixedLimitB) (stop (mixedLimitLaw n)) sure sure) atTop (𝓝 c) := by
  unfold c
  simpa only [mixed_sure_eq] using eq4_mixed_limit_ratio

theorem two_sure_sharp_finite : IsGLB finiteRatios c := by
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨n,m,X,Y,mx,my,rfl⟩ := hr
    exact (two_sure_finite_ratio_strict X Y mx my).le
  · intro q hq
    apply ge_of_tendsto two_sure_limit
    exact Eventually.of_forall (fun n=>hq ⟨2,3,mixedLimitB,mixedLimitLaw n,(mixedLimit_means n).1,(mixedLimit_means n).2.1,rfl⟩)

theorem two_sure_finite_nonattainment : c∉finiteRatios := by
  rintro ⟨n,m,X,Y,mx,my,h⟩
  exact (ne_of_lt (two_sure_finite_ratio_strict X Y mx my)) h

def integrableRatios : Set ℝ := {r | ∃ (PA PB : Measure ℝ) (A B : ℝ→ℝ),
  IsProbabilityMeasure PA ∧ IsProbabilityMeasure PB ∧ Measurable A ∧ Measurable B ∧
  Integrable A PA ∧ Integrable B PB ∧ (∀ᵐ t ∂PA,0≤A t) ∧ (∀ᵐ t ∂PB,0≤B t) ∧
  integralStage PA A 0=1 ∧ integralStage PB B 0=1 ∧
  r=h4F (integralStage PA A) (integralStage PB B) sure sure /
    r4F (integralStage PA A) (integralStage PB B) sure sure}

theorem finiteRatios_subset_integrable : finiteRatios ⊆ integrableRatios := by
  intro r hr
  obtain ⟨n,m,X,Y,mx,my,rfl⟩ := hr
  refine ⟨atomicMeasure X,atomicMeasure Y,nonnegId,nonnegId,inferInstance,inferInstance,
      measurable_id.max measurable_const,measurable_id.max measurable_const,
      integrable_atomic X _,integrable_atomic Y _,Eventually.of_forall (fun t=>le_max_right t 0),
      Eventually.of_forall (fun t=>le_max_right t 0),?_,?_,?_⟩
  · rw [atomic_nonnegId_stage,stop_at_zero,mx]
  · rw [atomic_nonnegId_stage,stop_at_zero,my]
  · rw [atomic_nonnegId_stage,atomic_nonnegId_stage]

theorem two_sure_sharp_integrable : IsGLB integrableRatios c := by
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨PA,PB,A,B,iA,iB,ha,hb,ia,ib,na,nb,ma,mb,rfl⟩ := hr
    letI := iA
    letI := iB
    exact (two_sure_integrable_ratio_strict PA PB A B ha hb ia ib na nb ma mb).le
  · intro q hq
    apply two_sure_sharp_finite.2
    intro r hr
    exact hq (finiteRatios_subset_integrable hr)

theorem two_sure_integrable_nonattainment : c∉integrableRatios := by
  rintro ⟨PA,PB,A,B,iA,iB,ha,hb,ia,ib,na,nb,ma,mb,h⟩
  letI := iA
  letI := iB
  exact (ne_of_lt (two_sure_integrable_ratio_strict PA PB A B ha hb ia ib na nb ma mb)) h

#print axioms two_sure_limit
#print axioms two_sure_sharp_finite
#print axioms two_sure_finite_nonattainment
#print axioms two_sure_sharp_integrable
#print axioms two_sure_integrable_nonattainment
end
end TwoSureSharp
