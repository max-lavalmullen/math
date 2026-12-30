import MathProofs.DecisionStoppingTimingMeasureMean
namespace DecisionStoppingTiming.Horizon
open MeasureTheory Finset Filter
open scoped MeasureTheory ENNReal
noncomputable section

variable {Ω:Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
def atomLaw (p:Ω→ℝ):Measure Ω:=∑ x,ENNReal.ofReal (p x) • Measure.dirac x

theorem atomLaw_probability (p:Ω→ℝ) (P:∀ x,0≤p x) (T:∑ x,p x=1):
    IsProbabilityMeasure (atomLaw p):=by
  constructor
  unfold atomLaw
  rw [Measure.finset_sum_apply _ _ Set.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>P i),T,ENNReal.ofReal_one]

theorem atomLaw_integrable (p f:Ω→ℝ):Integrable f (atomLaw p):=by
  unfold atomLaw
  apply integrable_finset_sum_measure.mpr
  intro i _
  exact (integrable_dirac (a:=i) (f:=f) (by simp)).smul_measure (by simp)

theorem atomLaw_integral (p f:Ω→ℝ) (P:∀ x,0≤p x):
    (∫ x,f x ∂atomLaw p)=∑ x,p x*f x:=by
  unfold atomLaw
  rw [integral_finset_sum_measure (fun i _=>(integrable_dirac (a:=i) (f:=f) (by simp)).smul_measure (by simp))]
  apply sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (P i)]
  rfl

/-- The mean-profile formula is actually sharp among bounded
submartingales: a finite probability law realizes every admissible
mean profile, with a feasible stopping time achieving the bound. -/
theorem mean_profile_measure_sharp (v d:ℕ→ℝ) (n:ℕ)
    (V:0≤v 0 ∧ v n≤1) (VM:Monotone v) (D0:d 0=0)
    [MeasurableSpace (Fin (n+2))] [MeasurableSingletonClass (Fin (n+2))]:
    let μ:=atomLaw (profileAtom v n)
    let F:Filtration ℕ (inferInstance:MeasurableSpace (Fin (n+2))):=
      Filtration.const ℕ _ le_rfl
    IsProbabilityMeasure μ ∧
      Submartingale (profileReward n) F μ ∧
      (∀ k,∀ᵐ x ∂μ,0≤profileReward n k x ∧ profileReward n k x≤1) ∧
      (∀ k,(∫ x,profileReward n k x ∂μ)=v (min k n)) ∧
      IsStoppingTime F (profileStop d n) ∧ (∀ x,profileStop d n x≤n) ∧
      (∫ x,profileReward n (profileStop d n x) x-d (profileStop d n x) ∂μ)=meanProfileBound v d n:=by
  let μ:=atomLaw (profileAtom v n)
  let F:Filtration ℕ (inferInstance:MeasurableSpace (Fin (n+2))):=Filtration.const ℕ _ le_rfl
  have P:=profileAtom_nonneg v n V VM
  haveI prob:IsProbabilityMeasure μ:=atomLaw_probability _ P (profileAtom_total v n)
  have B:∀ k x,0≤profileReward n k x ∧ profileReward n k x≤1:=by
    intro k x;unfold profileReward;split_ifs <;> norm_num
  have I:∀ k,Integrable (profileReward n k) μ:=fun k=>atomLaw_integrable _ _
  have S:Submartingale (profileReward n) F μ:=by
    apply submartingale_of_setIntegral_le
    · intro i
      change StronglyMeasurable (profileReward n i)
      exact (measurable_of_countable _).stronglyMeasurable
    · exact I
    · intro i j H s HS
      exact integral_mono_ae (I i).integrableOn (I j).integrableOn
        (Eventually.of_forall fun x=>profileReward_mono n x H)
  refine ⟨prob,S,fun k=>Eventually.of_forall (B k),?_,?_,profileStop_bound d n,?_⟩
  · intro k
    rw [atomLaw_integral _ _ P,profileReward_mean]
  · intro i
    change MeasurableSet {x|profileStop d n x ≤ i}
    exact (Set.to_countable _).measurableSet
  · rw [atomLaw_integral _ _ P,profileStop_exact v d n D0]

#print axioms atomLaw_probability
#print axioms mean_profile_measure_sharp
end
end DecisionStoppingTiming.Horizon
