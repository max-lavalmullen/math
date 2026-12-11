import MathProofs.PersuasionActualVertexExploitation
import MathProofs.PersuasionEmpiricalConcentration

/-! The fitted LP objective's error is controlled by the unconditional
prior estimate from all earlier states, including observations made
during exploration. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem empiricalState_is_prior (S : ℕ → Ω → I) (n : ℕ) (hn : 0<n) (ω : Ω) :
    (∀ i,0≤empiricalState S n ω i) ∧ ∑ i,empiricalState S n ω i=1 := by
  classical
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  refine ⟨fun i ↦ ?_,?_⟩
  · unfold empiricalState
    apply div_nonneg _ hN.le
    apply Finset.sum_nonneg
    intro j _
    by_cases h : S j ω=i <;> simp [stateIndicator,h]
  · have hi (j : ℕ) : (∑ i,stateIndicator i (S j ω))=1 := by
      rw [Finset.sum_eq_single (S j ω)]
      · simp [stateIndicator]
      · intro b _ hb
        simp [stateIndicator,hb.symm]
      · simp
    unfold empiricalState
    rw [← Finset.sum_div,Finset.sum_comm]
    simp [hi,hN.ne']

theorem empirical_L1_threshold_hoeffding
    (S : ℕ → Ω → I) (hI : iIndepFun S ν) (hS : ∀ j, Measurable (S j))
    (μ : I → ℝ) (hLaw : ∀ j i, ν.real {ω | S j ω=i}=μ i)
    (M g : ℝ) (hM : 0<M) (hg : 0<g) (t : ℕ) :
    let bad := {ω | g/4 < M*(∑ i,|empiricalState S t ω i-μ i|)}
    let δ := g/(4*M*(Fintype.card I:ℝ))
    ν.real bad≤2*(Fintype.card I:ℝ)*Real.exp (-2*(t:ℝ)*δ^2) := by
  dsimp only
  let m : ℝ := Fintype.card I
  let δ := g/(4*M*m)
  have hm : 0<m := by
    change (0:ℝ)<(Fintype.card I:ℝ)
    exact_mod_cast (Fintype.card_pos (α:=I))
  have hδ : 0<δ := div_pos hg (by positivity)
  cases t with
  | zero =>
    have H := measureReal_mono (Set.subset_univ
      {ω | g/4 < M*(∑ i,|empiricalState S 0 ω i-μ i|)}) (μ:=ν)
    have hm1 : (1:ℝ)≤m := by
      change (1:ℝ)≤(Fintype.card I:ℝ)
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card I≠0))
    simp only [measureReal_univ_eq_one,Nat.cast_zero,mul_zero,zero_mul,Real.exp_zero,mul_one] at H ⊢
    linarith
  | succ t =>
    have H := empirical_state_hoeffding S hI hS μ hLaw (Nat.succ_pos t) hδ.le
    refine (measureReal_mono ?_).trans H
    intro ω hbad
    change g/4 < M*(∑ i,|empiricalState S (t+1) ω i-μ i|) at hbad
    change ∃ i, δ ≤ |empiricalState S (t+1) ω i-μ i|
    by_contra! hn
    have hh : (∑ i,|empiricalState S (t+1) ω i-μ i|)≤m*δ := by
      calc
        _ ≤ ∑ _ : I,δ := Finset.sum_le_sum (fun i _ ↦ (hn i).le)
        _ = m*δ := by simp [m,nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hh hM.le
    have heq : M*(m*δ)=g/4 := by
      dsimp [δ]
      field_simp [hM.ne',hm.ne'] <;> ring
    linarith

theorem empirical_L1_bad_prob_geometric
    (S : ℕ → Ω → I) (hI : iIndepFun S ν) (hS : ∀ j, Measurable (S j))
    (μ : I → ℝ) (hLaw : ∀ j i, ν.real {ω | S j ω=i}=μ i)
    (M g : ℝ) (hM : 0<M) (hg : 0<g) :
    ∃ s ∈ Ioc (0:ℝ) 1, ∀ t : ℕ,
      ν.real {ω | g/4 < M*(∑ i,|empiricalState S t ω i-μ i|)} ≤
        2*(Fintype.card I:ℝ)*(1-s)^t := by
  let δ := g/(4*M*(Fintype.card I:ℝ))
  have hm : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hd : 0<δ := div_pos hg (by positivity)
  let s := 1-Real.exp (-2*δ^2)
  have ht : 0<Real.exp (-2*δ^2) := Real.exp_pos _
  have h1 : Real.exp (-2*δ^2)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hd])
  refine ⟨s,⟨sub_pos.mpr h1,(sub_le_self _ ht.le)⟩,fun t ↦ ?_⟩
  have H := empirical_L1_threshold_hoeffding S hI hS μ hLaw M g hM hg t
  have hs : 1-s=Real.exp (-2*δ^2) := by dsimp [s]; ring
  rw [hs,← Real.exp_nat_mul]
  have he : (t:ℝ)*(-2*δ^2) = -2*(t:ℝ)*δ^2 := by ring
  rwa [he]

#print axioms empiricalState_is_prior
#print axioms empirical_L1_threshold_hoeffding
#print axioms empirical_L1_bad_prob_geometric

end
end JointPriorBiasPersuasion
