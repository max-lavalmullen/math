import MathProofs.PersuasionObservablePolicyPayoff
import MathProofs.PersuasionAnyOptimizerExploitation

/-! Pointwise expected log regret for the actual observable controller
on the reachable relevant model. Every future round's policy uses its
observed history and exact certified LP, not the prior or bias. -/
namespace JointPriorBiasPersuasion
open Set Filter MeasureTheory ProbabilityTheory QueryPlan
open scoped Topology ENNReal
noncomputable section
variable {d : ℕ} {A Ω : Type*} [Fintype A] [DecidableEq A] [Encodable A]
  [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [MeasurableSpace (Fin (d+1))] [MeasurableSingletonClass (Fin (d+1))]

def fixedObservableController (d T : ℕ) (A : Type*)
    [Fintype A] [DecidableEq A] [Encodable A] : BatchCursor d A :=
  ⟨_,scanTemplates (chartProbe 0) (actualSearchTrials d T T A)⟩

def observableHistoryPayoff (μ : Fin (d+1) → ℝ) (label : NormalizedProbe (Fin (d+1)) → A)
    (T : ℕ) (s : A → Fin (d+1) → ℝ) (h : ProbeHistory (Fin (d+1))) : ℝ :=
  let p := fixedObservableController d T A
  finiteSenderStagePayoff μ label s (observablePolicyRound p T s (actualProbeFeedback label p h))

def observablePolicyRegret (μ : Fin (d+1) → ℝ) (label : NormalizedProbe (Fin (d+1)) → A)
    (T : ℕ) (s : A → Fin (d+1) → ℝ) (o : A → Fin (d+1) → ℝ) : ℝ :=
  ∑ t∈Finset.range T, sampleProbeHistories μ label t (fixedObservableController d T A)
    (fun h ↦ directSenderObjective μ s o-observableHistoryPayoff μ label T s h)

def trajectoryBad (μ : Fin (d+1) → ℝ) (M g : ℝ) (t : ℕ) (h : ProbeHistory (Fin (d+1))) : Bool :=
  decide (t=0 ∨ g/4 < M*(∑ i,|empiricalTrace (h.map Prod.fst) i-μ i|))

theorem trajectoryBad_geometric (S : ℕ → Ω → Fin (d+1)) (hInd : iIndepFun S ν)
    (hS : ∀ j,Measurable (S j))
    (μ : Fin (d+1) → ℝ) (hμLaw : ∀ j i,ν.real {ω | S j ω=i}=μ i)
    (label : NormalizedProbe (Fin (d+1)) → A) (M g : ℝ) (hM : 0<M) (hg : 0<g) :
    ∃ s∈Ioc (0:ℝ) 1, ∀ t T : ℕ,
      sampleProbeHistories μ label t (fixedObservableController d T A)
        (fun h ↦ if trajectoryBad μ M g t h then 1 else 0)≤
        2*(Fintype.card (Fin (d+1)):ℝ)*(1-s)^t := by
  obtain ⟨s,hs,H⟩ := adaptive_empirical_bad_geometric (Y:=A) (R:=Option (TrialBatch A d))
    S hInd hS μ hμLaw label M g hM hg
  refine ⟨s,hs,fun t T ↦ ?_⟩
  cases t with
  | zero =>
    simp [sampleProbeHistories,trajectoryBad]
    have H : (0:ℝ)≤(d:ℝ) := by positivity
    linarith
  | succ t =>
    simpa [trajectoryBad] using H (t+1) (fixedObservableController d T A)

theorem observablePolicyRegret_cap (μ : Fin (d+1) → ℝ) (hμ : ∀ i,0≤μ i) (hμ1 : ∑ i,μ i=1)
    (α : ℝ) (u s : A → Fin (d+1) → ℝ) (o : A → Fin (d+1) → ℝ) (ho : o∈weakDirectSet μ α u)
    (label : NormalizedProbe (Fin (d+1)) → A) (M : ℝ) (hM : 0≤M) (hs : ∀ a i, |s a i|≤M)
    (T : ℕ) : observablePolicyRegret μ label T s o≤2*M*(T:ℝ) := by
  have hO := senderObjective_abs_le μ hμ hμ1 s M hs ho.1
  unfold observablePolicyRegret
  calc
    _ ≤ ∑ _ ∈ Finset.range T,2*M := by
      apply Finset.sum_le_sum
      intro t _
      rw [← sampleProbeHistories_const μ hμ1 label t (fixedObservableController d T A) (2*M)]
      apply sampleProbeHistories_mono μ hμ
      intro h _
      have H := finiteSenderStagePayoff_bounded μ hμ hμ1 label s M hM hs
        (observablePolicyRound (fixedObservableController d T A) T s
          (actualProbeFeedback label (fixedObservableController d T A) h))
      change |observableHistoryPayoff μ label T s h|≤M at H
      linarith [(abs_le.mp hO).2,(abs_le.mp H).1]
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem actual_pointwise_regret_eventually (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u s : A → Fin (d+1) → ℝ)
    (η : ℝ) (hη : 0<η) (hμ : ∀ i,η≤μ i) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hReach : ∀ a, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (a₀ : A) (hprior : strictlyWins μ α u a₀ (fun _ ↦ 1))
    (S : ℕ → Ω → Fin (d+1)) (hInd : iIndepFun S ν) (hS : ∀ j, Measurable (S j))
    (hLaw : ∀ j i,ν.real {ω | S j ω=i}=μ i)
    (M : ℝ) (hM : 0<M) (hs : ∀ a i,|s a i|≤M) :
    ∃ o∈weakDirectSet μ α u,
      (∀ z∈weakDirectSet μ α u,directSenderObjective μ s z≤directSenderObjective μ s o) ∧
      ∃ C>0, ∀ᶠ T : ℕ in atTop, 1≤T ∧
        observablePolicyRegret μ label T s o≤C*Real.log (2*(T:ℝ)) := by
  have hμ₀ (i : Fin (d+1)) : 0≤μ i := hη.le.trans (hμ i)
  obtain ⟨y,hy⟩ := strictReference_from_reachability μ α u a₀ hprior hReach
  obtain ⟨c,hc,g,hg,o,ho,hOpt,hFit⟩ := any_empirical_optimizer_exploitation_bound μ hμ₀ hμ1 α u s
    M hM.le hs hy
  obtain ⟨K,hK,hLearn⟩ := actual_controller_learning_guarantee hd μ α u η hη hμ hμ1 label hLabel hReach
    y hy c hc
  obtain ⟨ε,hε,hBad⟩ := trajectoryBad_geometric S hInd hS μ hLaw label M g hM hg
  let B := 2*M
  let C := 8*M^2/g
  let D := 2*(Fintype.card (Fin (d+1)):ℝ)
  let L := B*K+(C+B*D/ε)/Real.log 2
  have hL : 0<L := add_pos_of_pos_of_nonneg (mul_pos (by positivity : 0<B) hK)
    (div_nonneg (add_nonneg (div_nonneg (by positivity) hg.le)
      (div_nonneg (mul_nonneg (show 0≤B by positivity) (show 0≤D by positivity)) hε.1.le))
      (Real.log_nonneg (by norm_num)))
  refine ⟨o,ho,hOpt,L,hL,?_⟩
  filter_upwards [hLearn] with T hT
  obtain ⟨hOne,hExp,r,hEval,hShape,hClose⟩ := hT
  let p := fixedObservableController d T A
  change eval label p.2=some r at hEval
  have hFeas : trialBatchLPFeasible r T=true := by
    obtain ⟨q,hq,hRes⟩ := eval_scan_returned_trial label (chartProbe 0) _ r hEval
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hq
    cases hn : decodeCertificateTemplate (A:=A) d n with
    | none =>
      unfold actualNumberedTrial at hRes
      rw [hn] at hRes
      simp [eval] at hRes
    | some l =>
      have h := evaluate_numbered_trial label T n l hn
      rw [hRes] at h
      exact ((feasibilityCheckedTrial_iff _ T l r).mp h.symm).2
  have hO := senderObjective_abs_le μ hμ₀ hμ1 s M hs ho.1
  let R (_ : ℕ) (h : ProbeHistory (Fin (d+1))) :=
    directSenderObjective μ s o-observableHistoryPayoff μ label T s h
  have hcap (t) (h : ProbeHistory (Fin (d+1))) (_ : h.length=t) : R t h≤B := by
    have H := finiteSenderStagePayoff_bounded μ hμ₀ hμ1 label s M hM.le hs
      (observablePolicyRound p T s (actualProbeFeedback label p h))
    change |observableHistoryPayoff μ label T s h|≤M at H
    have h₁ := (abs_le.mp hO).2
    have h₂ := (abs_le.mp H).1
    change directSenderObjective μ s o-observableHistoryPayoff μ label T s h≤2*M
    linarith
  have hgood (t) (h : ProbeHistory (Fin (d+1))) (hlen : h.length=t)
      (hNo : exploresAtPrefix label p h=0) (hb : trajectoryBad μ M g t h=false) : R t h≤C/(T:ℝ) := by
    have hbad : ¬(t=0 ∨ g/4 < M*(∑ i,|empiricalTrace (h.map Prod.fst) i-μ i|)) := of_decide_eq_false hb
    have ht : 0<t := Nat.pos_of_ne_zero (fun ht ↦ hbad (Or.inl ht))
    let μhat := empiricalTrace (h.map Prod.fst)
    have hEst : M*(∑ i,|μhat i-μ i|)≤g/4 := le_of_not_gt fun hh ↦ hbad (Or.inr hh)
    have hhat := empiricalTrace_is_prior (h.map Prod.fst) (by simpa [hlen] using ht)
    obtain ⟨z,hz,hzRows,hchosen,hbest⟩ := observed_policy_uses_empirical_optimum label p T s h r
      hEval hNo (rationalInset_lt_one d T hOne) hFeas
    have hActual := finite_direct_stage_truthful μ α u s label hLabel z hzRows (contractedBatchLikelihood r T)
      (fun a q hq ↦ (hShape a).2.2.2.2 q hq) hz
    have hR := hFit (contractedBatchLikelihood r T)
      (fun a ↦ ⟨(hShape a).1,(hShape a).2.1,(hShape a).2.2.1,(hShape a).2.2.2.1⟩)
      T hOne hClose μhat hhat.1 hhat.2 hEst z hz hbest
    have hPay : observableHistoryPayoff μ label T s h=directSenderObjective μ s z := by
      change finiteSenderStagePayoff μ label s (observablePolicyRound p T s (actualProbeFeedback label p h))=_
      rw [hchosen,hActual]
    change directSenderObjective μ s o-observableHistoryPayoff μ label T s h≤_
    rw [hPay]
    simpa only [C,div_div] using hR
  refine ⟨hOne,?_⟩
  exact history_regret_bound_split μ hμ₀ hμ1 label p T hOne R (trajectoryBad μ M g)
    B C K D ε (by positivity) (by positivity) hK.le (by positivity) hε.1 hε.2 hcap hgood
    hExp (fun t _ ↦ hBad t T)

theorem actual_pointwise_regret_all_positive_horizons (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u s : A → Fin (d+1) → ℝ)
    (η : ℝ) (hη : 0<η) (hμ : ∀ i,η≤μ i) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hReach : ∀ a, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (a₀ : A) (hprior : strictlyWins μ α u a₀ (fun _ ↦ 1))
    (S : ℕ → Ω → Fin (d+1)) (hInd : iIndepFun S ν) (hS : ∀ j, Measurable (S j))
    (hLaw : ∀ j i,ν.real {ω | S j ω=i}=μ i)
    (M : ℝ) (hM : 0<M) (hs : ∀ a i,|s a i|≤M) :
    ∃ o∈weakDirectSet μ α u,
      (∀ z∈weakDirectSet μ α u,directSenderObjective μ s z≤directSenderObjective μ s o) ∧
      ∃ C>0, ∀ T : ℕ, 1≤T →
        observablePolicyRegret μ label T s o≤C*Real.log (2*(T:ℝ)) := by
  obtain ⟨o,ho,hO,C,hC,hT⟩ := actual_pointwise_regret_eventually hd μ α u s η hη hμ hμ1
    label hLabel hReach a₀ hprior S hInd hS hLaw M hM hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp hT
  let L := max C (2*M*(N:ℝ)/Real.log 2)
  refine ⟨o,ho,hO,L,hC.trans_le (le_max_left ..),fun T hTp ↦ ?_⟩
  have ht : (1:ℝ)≤(T:ℝ) := by exact_mod_cast hTp
  have hlog : Real.log 2≤Real.log (2*(T:ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hnlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  by_cases hh : N≤T
  · exact (hN T hh).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hnlog.le.trans hlog))
  · have hsmall : (T:ℝ)≤(N:ℝ) := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hh))
    refine (observablePolicyRegret_cap μ (fun i ↦ hη.le.trans (hμ i)) hμ1 α u s o ho label M hM.le hs T).trans ?_
    calc
      _ ≤ 2*M*(N:ℝ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (2*M*(N:ℝ)/Real.log 2)*Real.log 2 := by field_simp [hnlog.ne']
      _ ≤ L*Real.log (2*(T:ℝ)) := mul_le_mul (le_max_right ..) hlog hnlog.le
        (hC.le.trans (le_max_left ..))

#print axioms actual_pointwise_regret_all_positive_horizons
end
end JointPriorBiasPersuasion
