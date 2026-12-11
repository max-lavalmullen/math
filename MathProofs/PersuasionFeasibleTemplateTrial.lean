import MathProofs.PersuasionRationalLearnedLP
import MathProofs.PersuasionPassingBatchSound

/-! The volume certificate and exact learned-LP feasibility test are
parts of the actual query controller, not assumptions about its output.
Absent labels are represented by an empty rational cell and can carry
only zero message weight. -/
namespace JointPriorBiasPersuasion
open Set QueryPlan
variable {d : ℕ} {A : Type*} [DecidableEq A] [Fintype A]

def emptyCandidate (d : ℕ) : RationalTrialCandidate d 1 :=
  ⟨fun _ ↦ 0,fun _ ↦ (fun _ ↦ 0,-1),0⟩

theorem emptyCandidate_body (d : ℕ) : (emptyCandidate d).body=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := ((tightenedChartCandidate_iff _ _ _).mp hx).2.2.2 (0:Fin 1)
  norm_num [emptyCandidate,rationalRowsReal_eq,Matrix.mulVec,dotProduct] at h

def selectBatchCandidate (l : TrialBatch A d) (a : A) :
    Σ m, RationalTrialCandidate d m :=
  match l with
  | [] => ⟨1,emptyCandidate d⟩
  | e::es => if e.1=a then e.2 else selectBatchCandidate es a

theorem selectedCandidate_body (l : TrialBatch A d) (a : A) :
    (selectBatchCandidate l a).2.body=batchBodyAt l a := by
  induction l with
  | nil => exact emptyCandidate_body d
  | cons e es ih =>
    rw [selectBatchCandidate,batchBodyAt]
    split
    · rename_i he
      rw [if_pos he]
    · rename_i he
      rw [if_neg he]
      exact ih

def trialBatchLPFeasible (l : TrialBatch A d) (T : ℕ) : Bool :=
  exactCertifiedLPTest (fun a ↦ (selectBatchCandidate l a).1)
    (fun a ↦ (selectBatchCandidate l a).2) (rationalInset d T)

noncomputable def contractedBatchBody (l : TrialBatch A d) (T : ℕ) (a : A) :
    Set (Fin d → ℝ) :=
  contractToward (batchBodyAt l a) (ratVector (selectBatchCandidate l a).2.seed)
    (rationalInset d T:ℝ)

noncomputable def contractedBatchLikelihood (l : TrialBatch A d) (T : ℕ) (a : A) :
    Set (Fin (d+1) → ℝ) := liftLikelihoodCoordinates '' contractedBatchBody l T a

theorem trialBatchLPFeasible_iff (l : TrialBatch A d) (T : ℕ)
    (hT : rationalInset d T < 1) :
    trialBatchLPFeasible l T=true ↔ (learnedDirectSet (contractedBatchLikelihood l T)).Nonempty := by
  rw [trialBatchLPFeasible,exactCertifiedLPTest_iff]
  have h : contractedLearnedCells (fun a ↦ (selectBatchCandidate l a).1)
      (fun a ↦ (selectBatchCandidate l a).2) (rationalInset d T) = contractedBatchLikelihood l T := by
    funext a
    unfold contractedLearnedCells contractedBatchLikelihood contractedBatchBody
    rw [contractedCandidate_body _ _ hT,selectedCandidate_body]
  rw [h]

def feasibilityCheckedTrial (T : ℕ) (l : RationalCertificateTemplate A d) :
    QueryPlan (Fin d → ℚ) A (Option (TrialBatch A d)) (batchGrade T l) :=
  QueryPlan.mapResult (Option.filter (fun out ↦ trialBatchLPFeasible out T)) (volumeCheckedTrial T l)

theorem feasibilityCheckedTrial_iff (label : (Fin d → ℚ) → A) (T : ℕ)
    (l : RationalCertificateTemplate A d) (r : TrialBatch A d) :
    QueryPlan.eval label (feasibilityCheckedTrial T l)=some r ↔
      QueryPlan.eval label (volumeCheckedTrial T l)=some r ∧ trialBatchLPFeasible r T=true := by
  rw [feasibilityCheckedTrial,QueryPlan.eval_mapResult]
  cases hr : QueryPlan.eval label (volumeCheckedTrial T l) with
  | none => simp
  | some c =>
    cases hp : trialBatchLPFeasible c T <;> simp_all

#print axioms emptyCandidate_body
#print axioms trialBatchLPFeasible_iff
#print axioms feasibilityCheckedTrial_iff
end JointPriorBiasPersuasion
