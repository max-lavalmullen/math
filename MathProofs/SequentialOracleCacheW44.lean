import MathProofs.SequentialOracleGridCertificateW39
import MathProofs.SequentialFastReplayW43
import MathProofs.SequentialOracleCacheW42

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2000000

def oracleCachedE_W44 (A : DyadicBox) : Option DyadicBox :=
  memoExpOneSideW43 ((A.squareBox.divInt 2).neg)

def oracleCachedNodeW44 (A E : DyadicBox) (C : ShiftObsCachedW40) : Option DyadicBox := do
  let R ← memoExpOneSideW43 (A.mul C.z).neg
  let H := (integer 1).add R.squareBox
  let D := ((integer 2).mul R).divPos H
  some (C.weight.mul ((C.gaussian.mul E).mul (D.squareBox.mul D)))

theorem oracleCachedNode_eq_w44 (A E : DyadicBox) (q : OracleObsW39) (C : ShiftObsCachedW40)
    (hE : oracleCachedE_W44 A = some E) (hC : shiftObsCachedAtW40 16 q = some C) :
    oracleShortNodeW39 A q = oracleCachedNodeW44 A E C := by
  obtain ⟨hz,hw,hg⟩ := shiftObsCachedAt_parts_w40 hC
  simp only [oracleCachedE_W44,memoExpOneSide_eq_w38] at hE
  unfold oracleShortNodeW39 dyadicOracleSechW39 oracleCachedNodeW44
  rw [←hz,←hw,hg,hE,memoExpOneSide_eq_w38]
  cases fineExpW38 (A.mul C.z).neg <;> rfl

def oracleCachedChunkW44 (A E : DyadicBox) (T : OracleObsW39 → ShiftObsCachedW40)
    (j : Fin 16) : Option DyadicBox :=
  sumBoxes (fun q ↦ oracleCachedNodeW44 A E (T q)) (oraclePrefixObsPanelW39 j)

theorem oracleCachedBox_eq_w44 (A E : DyadicBox) (T : OracleObsW39 → ShiftObsCachedW40)
    (hE : oracleCachedE_W44 A = some E) (hT : ∀ q, shiftObsCachedAtW40 16 q = some (T q)) :
    oracleShortBoxW39 A = sumBoxes (oracleCachedChunkW44 A E T) (List.finRange 16) := by
  have h : oracleCachedE_W42 A = some E := by
    simpa only [oracleCachedE_W42, oracleCachedE_W44, memoExpOneSide_eq_w38,
      MemoLatticeW41.memoExp_eq_w41] using hE
  rw [oracleCachedBox_eq_w42 A E T h hT]
  have hf : oracleCachedChunkW42 A E T = oracleCachedChunkW44 A E T := by
    funext j
    simp only [oracleCachedChunkW42, oracleCachedChunkW44, oracleCachedNodeW42,
      oracleCachedNodeW44, MemoLatticeW41.memoExp_eq_w41, memoExpOneSide_eq_w38]
  rw [hf]

#print axioms oracleCachedBox_eq_w44
end MathProofs.SequentialRobustLearning
