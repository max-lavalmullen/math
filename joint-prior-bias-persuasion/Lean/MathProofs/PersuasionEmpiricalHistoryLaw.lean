import MathProofs.PersuasionProbeHistoryLaw
import MathProofs.PersuasionEmpiricalObjectiveConcentration
import Mathlib.Data.List.OfFn

/-! The fresh input-state marginal of the observed adaptive experiment
is the ordinary i.i.d. product law. Therefore empirical concentration
holds on the whole probing history, without conditioning on completion. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section
variable {I Ω : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem empiricalInputProduct_finite_sum (μ : I → ℝ) (n : ℕ) (f : List I → ℝ) :
    empiricalInputProduct μ n f=
      ∑ x : Fin n → I, (∏ i,μ (x i))*f (List.ofFn x) := by
  classical
  induction n generalizing f with
  | zero => simp [empiricalInputProduct]
  | succ n ih =>
    rw [empiricalInputProduct]
    simp_rw [ih]
    simp_rw [Finset.mul_sum,← mul_assoc]
    have hProd :
        (∑ z : I × (Fin n → I), (μ z.1 * ∏ i,μ (z.2 i))*f (z.1::List.ofFn z.2)) =
          ∑ a : I,∑ x : Fin n → I,(μ a * ∏ i,μ (x i))*f (a::List.ofFn x) :=
      Fintype.sum_prod_type _
    rw [← hProd]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ I)) _ _ ?_
    intro z
    change μ z.1*(∏ i,μ (z.2 i))*f (z.1::List.ofFn z.2)=
      (∏ i,μ (Fin.cons (α := fun _ ↦ I) z.1 z.2 i))*f (List.ofFn (Fin.cons (α := fun _ ↦ I) z.1 z.2))
    simp only [List.ofFn_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem independent_prefix_real_mass (S : ℕ → Ω → I) (hInd : iIndepFun S ν)
    (μ : I → ℝ) (hLaw : ∀ j i, ν.real {ω | S j ω=i}=μ i)
    {n : ℕ} (x : Fin n → I) :
    ν.real {ω | (fun j : Fin n ↦ S j ω)=x}=∏ j,μ (x j) := by
  have hI := hInd.precomp (g := fun j : Fin n ↦ (j:ℕ)) Fin.val_injective
  have H := hI.measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin n))
    (sets := fun j ↦ ({x j}:Set I)) (fun j _ ↦ measurableSet_singleton _)
  have H' := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_prod] at H'
  have hSet : {ω | (fun j : Fin n ↦ S j ω)=x} =
      ⋂ j∈(Finset.univ : Finset (Fin n)), S j ⁻¹' ({x j}:Set I) := by
    ext ω
    simp [funext_iff]
  rw [hSet]
  exact H'.trans (Finset.prod_congr rfl (fun j _ ↦ hLaw j (x j)))

theorem empiricalInputProduct_indicator (S : ℕ → Ω → I) (hInd : iIndepFun S ν)
    (hS : ∀ j, Measurable (S j))
    (μ : I → ℝ) (hLaw : ∀ j i, ν.real {ω | S j ω=i}=μ i)
    (n : ℕ) (P : List I → Prop) [DecidablePred P] :
    empiricalInputProduct μ n (fun x ↦ if P x then 1 else 0)=
      ν.real {ω | P (List.ofFn (fun j : Fin n ↦ S j ω))} := by
  classical
  let X : Ω → (Fin n → I) := fun ω j ↦ S j ω
  let good : Finset (Fin n → I) := Finset.univ.filter (fun x ↦ P (List.ofFn x))
  have hMeas : ∀ x ∈ good, MeasurableSet (X ⁻¹' {x}) := by
    intro x _
    have e : X ⁻¹' {x}=⋂ j : Fin n, (S j) ⁻¹' ({x j}:Set I) := by
      ext ω; simp [X,funext_iff]
    rw [e]
    exact MeasurableSet.iInter fun j ↦ (hS j) (measurableSet_singleton _)
  have hE : {ω | P (List.ofFn (fun j : Fin n ↦ S j ω))}=X ⁻¹' ↑good := by
    ext ω; simp [X,good]
  rw [empiricalInputProduct_finite_sum,hE,← sum_measureReal_preimage_singleton good hMeas]
  have hSum : ∑ x∈good,ν.real (X ⁻¹' {x}) = ∑ x∈good,∏ j,μ (x j) :=
    Finset.sum_congr rfl fun x _ ↦ independent_prefix_real_mass S hInd μ hLaw x
  rw [hSum]
  dsimp only [good]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

def empiricalTrace (h : List I) (i : I) : ℝ :=
  ((h.map (stateIndicator i)).sum)/(h.length:ℝ)

theorem empiricalTrace_ofFn (S : ℕ → Ω → I) (t : ℕ) (ω : Ω) (i : I) :
    empiricalTrace (List.ofFn fun j : Fin t ↦ S j ω) i=empiricalState S t ω i := by
  unfold empiricalTrace empiricalState
  rw [List.length_ofFn,List.map_ofFn,List.sum_ofFn]
  change (∑ k : Fin t,stateIndicator i (S k ω))/(t:ℝ)=_
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ stateIndicator i (S j ω))]

theorem adaptive_empirical_bad_geometric {Y R : Type*} [Nonempty I]
    (S : ℕ → Ω → I) (hInd : iIndepFun S ν) (hS : ∀ j, Measurable (S j))
    (μ : I → ℝ) (hLaw : ∀ j i, ν.real {ω | S j ω=i}=μ i)
    (label : NormalizedProbe I → Y)
    (M g : ℝ) (hM : 0<M) (hg : 0<g) :
    ∃ s ∈ Ioc (0:ℝ) 1, ∀ t : ℕ, ∀ p : QueryPlan.Cursor (NormalizedProbe I) Y R,
      sampleProbeHistories μ label t p (fun h ↦
        if g/4 < M*(∑ i,|empiricalTrace (h.map Prod.fst) i-μ i|) then 1 else 0) ≤
          2*(Fintype.card I:ℝ)*(1-s)^t := by
  classical
  obtain ⟨s,hs,h⟩ := empirical_L1_bad_prob_geometric S hInd hS μ hLaw M g hM hg
  refine ⟨s,hs,fun t p ↦ ?_⟩
  rw [input_marginal_unconditional μ label t p (fun x ↦ if g/4 < M*(∑ i,|empiricalTrace x i-μ i|) then 1 else 0)]
  rw [empiricalInputProduct_indicator S hInd hS μ hLaw t]
  simpa only [empiricalTrace_ofFn] using h t

#print axioms empiricalInputProduct_finite_sum
#print axioms independent_prefix_real_mass
#print axioms adaptive_empirical_bad_geometric
end
end JointPriorBiasPersuasion
