import MathProofs.PersuasionActualLearningGuarantee
import MathProofs.PersuasionEmpiricalLPStrategy
import MathProofs.PersuasionHistoryRegretAccounting

/-! An observable finite-horizon signaling policy and its genuine
conditional expected sender payoff. Search uses a binary signal; the
empirical fit uses a finite direct recommendation kernel. The unknown
prior and receiver behavior appear only in evaluating the fixed
policy, never in its choice of a kernel from its observation history. -/
namespace JointPriorBiasPersuasion
open Set QueryPlan
noncomputable section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Encodable A]

inductive FiniteSenderStage (I A : Type*) [Fintype I] [Fintype A] where
  | pool
  | probe (q : NormalizedProbe I)
  | direct (x : A → I → ℝ) (hx : DirectRows x)

def poolLikelihood (d : ℕ) : NormalizedProbe (Fin (d+1)) :=
  ⟨fun _ ↦ ((d+1:ℕ):ℝ)⁻¹,⟨fun _ ↦ by positivity,by
    simp [show ((d:ℝ)+1)≠0 by positivity]⟩⟩

def complementaryLikelihood (q : NormalizedProbe (Fin (d+1))) : NormalizedProbe (Fin (d+1)) :=
  let w := fun i ↦ 1-q.val i
  have hw : ∀ i,0≤w i := fun i ↦ sub_nonneg.mpr (likelihood_probe_mem_unit q.property i).2
  if h : 0<columnTotal w then ⟨normalizedColumn w,normalizedColumn_mem hw h⟩ else poolLikelihood d

theorem complementary_likelihood_for_positive_mass (q : NormalizedProbe (Fin (d+1)))
    (h : 0<columnTotal (fun i ↦ 1-q.val i)) :
    (complementaryLikelihood q).val=normalizedColumn (fun i ↦ 1-q.val i) := by simp [complementaryLikelihood,h]

def labelOnColumn (label : NormalizedProbe (Fin (d+1)) → A) (x : A → Fin (d+1) → ℝ)
    (hx : DirectRows x) (a : A) : A :=
  if h : 0<columnTotal (x a) then label ⟨normalizedColumn (x a),normalizedColumn_mem (hx.1 a) h⟩
  else a

def finiteSenderStagePayoff (μ : Fin (d+1) → ℝ) (label : NormalizedProbe (Fin (d+1)) → A)
    (s : A → Fin (d+1) → ℝ) :
    FiniteSenderStage (Fin (d+1)) A → ℝ
  | .pool => ∑ i, μ i*s (label (poolLikelihood d)) i
  | .probe q => ∑ i, μ i*(q.val i*s (label q) i+(1-q.val i)*s (label (complementaryLikelihood q)) i)
  | .direct x hx => ∑ i, μ i*(∑ a, x a i*s (labelOnColumn label x hx a) i)

theorem finiteSenderStagePayoff_bounded (μ : Fin (d+1) → ℝ) (hμ : ∀ i,0≤μ i)
    (hμ1 : ∑ i,μ i=1) (label : NormalizedProbe (Fin (d+1)) → A)
    (s : A → Fin (d+1) → ℝ) (M : ℝ) (hM : 0≤M) (hs : ∀ a i, |s a i|≤M)
    (p : FiniteSenderStage (Fin (d+1)) A) : |finiteSenderStagePayoff μ label s p|≤M := by
  have hAvg : ∀ f : Fin (d+1) → ℝ, (∀ i,|f i|≤M) → |∑ i, μ i*f i|≤M := by
    intro f hf
    calc
      _ ≤ ∑ i,|μ i*f i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i,μ i*|f i| := Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul,abs_of_nonneg (hμ i)]
      _ ≤ ∑ i,μ i*M := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) (hμ i)
      _ = M := by rw [← Finset.sum_mul,hμ1,one_mul]
  cases p with
  | pool => exact hAvg _ (fun i ↦ hs _ i)
  | probe q =>
    apply hAvg
    intro i
    have h₁ : 0≤q.val i := q.property.1 i
    have h₂ : 0≤1-q.val i := sub_nonneg.mpr (likelihood_probe_mem_unit q.property i).2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
    calc
      _ ≤ q.val i*M+(1-q.val i)*M := add_le_add
        (mul_le_mul_of_nonneg_left (hs _ i) h₁) (mul_le_mul_of_nonneg_left (hs _ i) h₂)
      _ = _ := by ring
  | direct x hx =>
    apply hAvg
    intro i
    calc
      _ ≤ ∑ a,|x a i*s (labelOnColumn label x hx a) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a,x a i*|s (labelOnColumn label x hx a) i| :=
        Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul,abs_of_nonneg (hx.1 a i)]
      _ ≤ ∑ a,x a i*M := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hs _ i) (hx.1 a i)
      _ = M := by rw [← Finset.sum_mul,hx.2 i,one_mul]

theorem finite_direct_stage_truthful (μ : Fin (d+1) → ℝ) (α : ℝ) (u s : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (x : A → Fin (d+1) → ℝ) (hx : DirectRows x)
    (Q : A → Set (Fin (d+1) → ℝ)) (hQ : ∀ a q, q∈Q a → strictlyWins μ α u a q)
    (hFit : x∈learnedDirectSet Q) :
    finiteSenderStagePayoff μ label s (.direct x hx)=directSenderObjective μ s x := by
  unfold finiteSenderStagePayoff directSenderObjective
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases hpos : 0<columnTotal (x a)
  · have h := (hFit.2 a).resolve_left hpos.ne'
    have hStrict := hQ a _ h
    let q : NormalizedProbe (Fin (d+1)) := ⟨normalizedColumn (x a),normalizedColumn_mem (hx.1 a) hpos⟩
    have hWin : label q=a := by
      by_contra haba
      exact (not_lt_of_ge (hLabel q a)) (hStrict (label q) haba)
    change x a i*s (labelOnColumn label x hx a) i=x a i*s a i
    rw [labelOnColumn,dif_pos hpos]
    exact congrArg (fun b ↦ x a i*s b i) hWin
  · have hz : columnTotal (x a)=0 := le_antisymm (le_of_not_gt hpos) (columnTotal_nonneg (hx.1 a))
    have him := congrFun (columnTotal_eq_zero_forces_zero (hx.1 a) hz) i
    change x a i=0 at him
    rw [him,zero_mul,zero_mul]

abbrev BatchCursor (d : ℕ) (A : Type*) :=
  Cursor (NormalizedProbe (Fin (d+1))) A (Option (TrialBatch A d))

def observedExperimentHistory (d : ℕ) (A : Type*) :=
  List (Fin (d+1) × Option A)

def observedCursor (p : BatchCursor d A) (h : observedExperimentHistory d A) : BatchCursor d A :=
  QueryPlan.after p (h.map Prod.snd)

def actualProbeFeedback (label : NormalizedProbe (Fin (d+1)) → A) :
    BatchCursor d A → ProbeHistory (Fin (d+1)) → observedExperimentHistory d A
  | _, [] => []
  | p, (i,b)::xs => (i,if b then (currentQuery p).map label else none)::
      actualProbeFeedback label (stepProbeHistory label p b) xs

theorem observedCursor_exact (label : NormalizedProbe (Fin (d+1)) → A) (p : BatchCursor d A)
    (h : ProbeHistory (Fin (d+1))) :
    observedCursor p (actualProbeFeedback label p h)=recordProbeHistory label p h := by
  induction h generalizing p with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨i,b⟩
    simp only [observedCursor,actualProbeFeedback,List.map_cons,after,recordProbeHistory]
    exact ih (stepProbeHistory label p b)

theorem observedStates_exact (label : NormalizedProbe (Fin (d+1)) → A) (p : BatchCursor d A)
    (h : ProbeHistory (Fin (d+1))) :
    (actualProbeFeedback label p h).map Prod.fst=h.map Prod.fst := by
  induction h generalizing p with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨i,b⟩
    simp [actualProbeFeedback,ih]

def observablePolicyRound (p : BatchCursor d A) (T : ℕ) (s : A → Fin (d+1) → ℝ)
    (h : observedExperimentHistory d A) : FiniteSenderStage (Fin (d+1)) A := by
  let now := observedCursor p h
  classical
  exact match currentQuery now with
    | some q => .probe q
    | none =>
      match resultOfCursor now with
      | some (some r) =>
        match empiricalBatchStrategy r T (empiricalTrace (h.map Prod.fst)) s with
        | some x => if hx : DirectRows x then .direct x hx else .pool
        | none => .pool
      | _ => .pool

theorem not_exploring_result (label : NormalizedProbe (Fin (d+1)) → A)
    (p : BatchCursor d A) (h : ProbeHistory (Fin (d+1))) (r : TrialBatch A d)
    (hEval : eval label p.2=some r) (hNo : exploresAtPrefix label p h=0) :
    currentQuery (observedCursor p (actualProbeFeedback label p h))=none ∧
      resultOfCursor (observedCursor p (actualProbeFeedback label p h))=some (some r) := by
  rw [observedCursor_exact]
  have he := eval_recordProbeHistory label p h
  rw [hEval] at he
  unfold exploresAtPrefix at hNo
  generalize hNow : recordProbeHistory label p h = now at he hNo ⊢
  rcases now with ⟨n,now⟩
  cases now with
  | done =>
    exact ⟨rfl,congrArg some he⟩
  | ask q next =>
    norm_num [currentQuery] at hNo

theorem observed_policy_uses_empirical_optimum
    (label : NormalizedProbe (Fin (d+1)) → A) (p : BatchCursor d A) (T : ℕ)
    (s : A → Fin (d+1) → ℝ) (h : ProbeHistory (Fin (d+1))) (r : TrialBatch A d)
    (hEval : eval label p.2=some r) (hNo : exploresAtPrefix label p h=0)
    (hT : rationalInset d T<1) (hFeas : trialBatchLPFeasible r T=true) :
    let μhat := empiricalTrace (h.map Prod.fst)
    ∃ z∈learnedDirectSet (contractedBatchLikelihood r T), ∃ hz : DirectRows z,
      observablePolicyRound p T s (actualProbeFeedback label p h)=.direct z hz ∧
      ∀ x∈learnedDirectSet (contractedBatchLikelihood r T),
        directSenderObjective μhat s x≤directSenderObjective μhat s z := by
  obtain ⟨hn,hr⟩ := not_exploring_result label p h r hEval hNo
  obtain ⟨z,hz,hZ,hm⟩ := empiricalBatchStrategy_spec r T hT (empiricalTrace (h.map Prod.fst)) s hFeas
  refine ⟨z,hZ,hZ.1,?_,hm⟩
  unfold observablePolicyRound
  simp only [hn,hr,observedStates_exact label p h,hz,dif_pos hZ.1]

#print axioms finite_direct_stage_truthful
#print axioms finiteSenderStagePayoff_bounded
#print axioms observed_policy_uses_empirical_optimum
end
end JointPriorBiasPersuasion
