import MathProofs.PersuasionActualPointwiseRegret
import MathProofs.PersuasionUnknownRelevantController

/-! Original full-alphabet controller with an unknown set of relevant
actions. The weak oracle ranges over zero-extended relevant strategies;
the policy itself has no access to that set. -/
namespace JointPriorBiasPersuasion
open Set Filter MeasureTheory ProbabilityTheory QueryPlan
open scoped Topology ENNReal
noncomputable section
variable {d : ℕ} {A Ω : Type*} [Fintype A] [DecidableEq A] [Encodable A]
  [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [MeasurableSpace (Fin (d+1))] [MeasurableSingletonClass (Fin (d+1))]

theorem extendRelevant_weaklyObedient (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (Z : Finset A)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hZ : ∀ q,label q∈Z)
    (o : Z → Fin (d+1) → ℝ) (ho : o∈weakDirectSet μ α (fun a : Z ↦ u a.val)) :
    extendRelevantDirect Z o∈weakDirectSet μ α u := by
  have hc (q : Fin (d+1) → ℝ) (hq : q∈likelihoodSimplex (Fin (d+1))) :
      ∃ b∈Z,weaklyWins μ α u b q := ⟨label ⟨q,hq⟩,hZ _,hLabel _⟩
  refine ⟨extendRelevantRows Z o ho.1,fun a ↦ ?_⟩
  by_cases ha : a∈Z
  · simp only [extendRelevantDirect,dif_pos ha]
    exact (weak_relevant_restriction_equivalent μ α u Z hc (o ⟨a,ha⟩) (ho.1.1 ⟨a,ha⟩) a ha).mp
      (fun b hb ↦ ho.2 ⟨a,ha⟩ ⟨b,hb⟩)
  · simp [extendRelevantDirect,ha,weaklyWins,receiverLikelihoodScore]

theorem actual_unknown_relevant_regret_eventually (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u s : A → Fin (d+1) → ℝ)
    (η : ℝ) (hη : 0<η) (hμ : ∀ i,η≤μ i) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (Z : Finset A) (hZ : ∀ q,label q∈Z)
    (hReach : ∀ a∈Z, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (a₀ : A) (ha₀ : a₀∈Z) (hprior : strictlyWins μ α u a₀ (fun _ ↦ 1))
    (S : ℕ → Ω → Fin (d+1)) (hInd : iIndepFun S ν) (hS : ∀ j, Measurable (S j))
    (hLaw : ∀ j i,ν.real {ω | S j ω=i}=μ i)
    (M : ℝ) (hM : 0<M) (hs : ∀ a i,|s a i|≤M) :
    ∃ o∈weakDirectSet μ α (fun a : Z ↦ u a.val),
      (∀ z∈weakDirectSet μ α (fun a : Z ↦ u a.val),
        directSenderObjective μ (fun a : Z ↦ s a.val) z≤directSenderObjective μ (fun a : Z ↦ s a.val) o) ∧
      ∃ C>0, ∀ᶠ T : ℕ in atTop, 1≤T ∧
        observablePolicyRegret μ label T s (extendRelevantDirect Z o)≤C*Real.log (2*(T:ℝ)) := by
  have hμ₀ (i : Fin (d+1)) : 0≤μ i := hη.le.trans (hμ i)
  obtain ⟨y,hy⟩ := relevant_strict_reference μ α u Z hReach a₀ ha₀ hprior
  let uZ (a : Z) := u a.val
  let sZ (a : Z) := s a.val
  obtain ⟨c,hc,g,hg,o,ho,hOpt,hFit⟩ := any_empirical_optimizer_exploitation_bound μ hμ₀ hμ1 α uZ sZ
    M hM.le (fun a i ↦ hs a.val i) hy
  obtain ⟨K,hK,hLearn⟩ := actual_controller_unknown_relevant_guarantee hd μ α u η hη hμ hμ1 label hLabel Z hZ hReach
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
  obtain ⟨hOne,hExp,r,hEval,hShape,hClose,hEmpty⟩ := hT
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
  let oA := extendRelevantDirect Z o
  have hO := senderObjective_abs_le μ hμ₀ hμ1 s M hs (extendRelevantRows Z o ho.1)
  have hoEq : directSenderObjective μ s oA=directSenderObjective μ sZ o := extendRelevantPayoff Z μ s o
  let R (_ : ℕ) (h : ProbeHistory (Fin (d+1))) :=
    directSenderObjective μ s oA-observableHistoryPayoff μ label T s h
  have hcap (t) (h : ProbeHistory (Fin (d+1))) (_ : h.length=t) : R t h≤B := by
    have H := finiteSenderStagePayoff_bounded μ hμ₀ hμ1 label s M hM.le hs
      (observablePolicyRound p T s (actualProbeFeedback label p h))
    change |observableHistoryPayoff μ label T s h|≤M at H
    have h₁ := (abs_le.mp hO).2
    have h₂ := (abs_le.mp H).1
    change directSenderObjective μ s oA-observableHistoryPayoff μ label T s h≤2*M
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
    let Q := contractedBatchLikelihood r T
    have hActual := finite_direct_stage_truthful μ α u s label hLabel z hzRows Q
      (fun a q hq ↦ by
        by_cases ha : a∈Z
        · exact (hShape a ha).2.2.2.2 q hq
        · change q∈contractedBatchLikelihood r T a at hq
          rw [hEmpty a ha] at hq
          exact False.elim (notMem_empty q hq)) hz
    let Qz (a : Z) := Q a.val
    let zZ := restrictRelevantDirect Z z
    have ⟨hzZ,hzZero⟩ := (restrictRelevant_learned_iff Z Q z hEmpty).mp hz
    have hbestZ := restrictedEmpirical_optimum Z Q hEmpty z hz μhat s hbest
    have hOptZ := hFit Qz
      (fun a ↦ ⟨(hShape a a.prop).1,(hShape a a.prop).2.1,(hShape a a.prop).2.2.1,by
        rw [relevant_restrictedWeakCell_eq μ α u Z label hLabel hZ a]
        exact (hShape a a.prop).2.2.2.1⟩)
      T hOne (fun a v hv ↦ by
        change v∈weakCell μ α (fun a : Z ↦ u a.val) a at hv
        rw [relevant_restrictedWeakCell_eq μ α u Z label hLabel hZ a] at hv
        exact hClose a a.prop v hv) μhat hhat.1 hhat.2 hEst zZ hzZ hbestZ
    have hzEq : directSenderObjective μ s z=directSenderObjective μ sZ zZ := by
      rw [← extendRelevantPayoff Z μ s zZ]
      rw [show extendRelevantDirect Z zZ=z from extend_restrict_relevant Z z hzZero]
    have hPay : observableHistoryPayoff μ label T s h=directSenderObjective μ s z := by
      change finiteSenderStagePayoff μ label s (observablePolicyRound p T s (actualProbeFeedback label p h))=_
      rw [hchosen,hActual]
    change directSenderObjective μ s oA-observableHistoryPayoff μ label T s h≤_
    rw [hPay,hoEq,hzEq]
    simpa only [C,div_div] using hOptZ
  refine ⟨hOne,?_⟩
  exact history_regret_bound_split μ hμ₀ hμ1 label p T hOne R (trajectoryBad μ M g)
    B C K D ε (by positivity) (by positivity) hK.le (by positivity) hε.1 hε.2 hcap hgood
    hExp (fun t _ ↦ hBad t T)

theorem actual_unknown_relevant_regret_all_positive_horizons (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u s : A → Fin (d+1) → ℝ)
    (η : ℝ) (hη : 0<η) (hμ : ∀ i,η≤μ i) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (Z : Finset A) (hZ : ∀ q,label q∈Z)
    (hReach : ∀ a∈Z, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (a₀ : A) (ha₀ : a₀∈Z) (hprior : strictlyWins μ α u a₀ (fun _ ↦ 1))
    (S : ℕ → Ω → Fin (d+1)) (hInd : iIndepFun S ν) (hS : ∀ j, Measurable (S j))
    (hLaw : ∀ j i,ν.real {ω | S j ω=i}=μ i)
    (M : ℝ) (hM : 0<M) (hs : ∀ a i,|s a i|≤M) :
    ∃ o∈weakDirectSet μ α (fun a : Z ↦ u a.val),
      (∀ z∈weakDirectSet μ α (fun a : Z ↦ u a.val),
        directSenderObjective μ (fun a : Z ↦ s a.val) z≤directSenderObjective μ (fun a : Z ↦ s a.val) o) ∧
      ∃ C>0, ∀ T : ℕ, 1≤T →
        observablePolicyRegret μ label T s (extendRelevantDirect Z o)≤C*Real.log (2*(T:ℝ)) := by
  obtain ⟨o,ho,hO,C,hC,hT⟩ := actual_unknown_relevant_regret_eventually hd μ α u s η hη hμ hμ1
    label hLabel Z hZ hReach a₀ ha₀ hprior S hInd hS hLaw M hM hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp hT
  let L := max C (2*M*(N:ℝ)/Real.log 2)
  refine ⟨o,ho,hO,L,hC.trans_le (le_max_left ..),fun T hTp ↦ ?_⟩
  have ht : (1:ℝ)≤(T:ℝ) := by exact_mod_cast hTp
  have hlog : Real.log 2≤Real.log (2*(T:ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hnlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  by_cases hh : N≤T
  · exact (hN T hh).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hnlog.le.trans hlog))
  · have hsmall : (T:ℝ)≤(N:ℝ) := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hh))
    refine (observablePolicyRegret_cap μ (fun i ↦ hη.le.trans (hμ i)) hμ1 α u s (extendRelevantDirect Z o)
      (extendRelevant_weaklyObedient μ α u Z label hLabel hZ o ho) label M hM.le hs T).trans ?_
    calc
      _ ≤ 2*M*(N:ℝ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (2*M*(N:ℝ)/Real.log 2)*Real.log 2 := by field_simp [hnlog.ne']
      _ ≤ L*Real.log (2*(T:ℝ)) := mul_le_mul (le_max_right ..) hlog hnlog.le
        (hC.le.trans (le_max_left ..))

#print axioms actual_unknown_relevant_regret_all_positive_horizons
end
end JointPriorBiasPersuasion
