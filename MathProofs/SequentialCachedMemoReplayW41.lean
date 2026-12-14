import MathProofs.SequentialMemoLatticeW41Certified
import MathProofs.SequentialHighStateObsCacheW40

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1400000

def shiftRiskNodeMemoW41 (A B U K : DyadicBox) (C : ShiftObsCachedW40) : Option DyadicBox := do
  let P ← shiftRiskBranchHoistW40 MemoLatticeW41.memoExp A B U (C.z.add (A.mul U)) K
  let Q ← shiftRiskBranchHoistW40 MemoLatticeW41.memoExp A B U (C.z.neg.add (A.mul U)) K
  let D := (((integer 2).mul U).mul C.gaussian).mul (P.add Q)
  some (C.weight.mul D)

def shiftRiskChunkMemoW41 (A B U K : DyadicBox) (T : ShiftRiskObsW38 → ShiftObsCachedW40)
    (j : Fin 13) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftRiskNodeMemoW41 A B U K (T q)) (shiftRiskObsPanelW38 j)

theorem shiftRiskChunkMemo_eq_w41 (A B U K : DyadicBox) (T : ShiftRiskObsW38 → ShiftObsCachedW40)
    (j : Fin 13) :
    shiftRiskChunkMemoW41 A B U K T j = shiftRiskChunkCacheW40 A B U K T j := by
  simp only [shiftRiskChunkMemoW41,shiftRiskChunkCacheW40,shiftRiskNodeMemoW41,
    shiftRiskNodeCacheW40,MemoLatticeW41.memoExp_eq_w41]

def shiftHighStateNodeMemoW41 (A B U K : DyadicBox) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let p ← signedForecastHoistW40 MemoLatticeW41.memoExp B U (C.z.add (A.mul U)) K
  let q ← signedForecastHoistW40 MemoLatticeW41.memoExp B U (C.z.neg.add (A.mul U)) K
  let h := ratio 1 2
  some (C.weight.mul ((((integer 2).mul U).mul C.gaussian).mul
    (((h.sub p).squareBox).add ((h.sub q).squareBox))))

def shiftHighStateChunkMemoW41 (A B U K : DyadicBox) (T : ShiftObsW38 → ShiftObsCachedW40)
    (j : Fin 14) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftHighStateNodeMemoW41 A B U K (T q)) (shiftObsPanelW38 j)

theorem shiftHighStateChunkMemo_eq_w41 (A B U K : DyadicBox) (T : ShiftObsW38 → ShiftObsCachedW40)
    (j : Fin 14) :
    shiftHighStateChunkMemoW41 A B U K T j = shiftHighStateChunkCacheW40 A B U K T j := by
  simp only [shiftHighStateChunkMemoW41,shiftHighStateChunkCacheW40,
    shiftHighStateNodeMemoW41,shiftHighStateNodeCachedW40,MemoLatticeW41.memoExp_eq_w41]

def shiftFixedNodeMemoW41 (A B K U : DyadicBox) (C : ShiftObsCachedW40) : Option DyadicBox := do
  let Z := C.z
  let T := A.mul U
  let BU := B.mul U
  let P ← dyadicNormBranchW40 MemoLatticeW41.memoExp K BU (Z.add T)
  let N ← dyadicNormBranchW40 MemoLatticeW41.memoExp K BU (Z.neg.add T)
  let coeff := ((U.mul Z).mul C.gaussian).mul (B.mul (U.squareBox.mul U))
  some (C.weight.mul (coeff.mul (P.sub N)))

def shiftFixedChunkMemoW41 (A B K U : DyadicBox) (T : ShiftFixedObsW39 → ShiftObsCachedW40)
    (j : Fin 14) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftFixedNodeMemoW41 A B K U (T q)) (shiftFixedObsPanelW39 j)

theorem shiftFixedChunkMemo_eq_w41 (A B K U : DyadicBox) (T : ShiftFixedObsW39 → ShiftObsCachedW40)
    (j : Fin 14) :
    shiftFixedChunkMemoW41 A B K U T j = shiftFixedChunkCacheW40 A B K U T j := by
  simp only [shiftFixedChunkMemoW41,shiftFixedChunkCacheW40,shiftFixedNodeMemoW41,
    shiftFixedNodeCacheW40,MemoLatticeW41.memoExp_eq_w41]

#print axioms shiftRiskChunkMemo_eq_w41
#print axioms shiftHighStateChunkMemo_eq_w41
#print axioms shiftFixedChunkMemo_eq_w41
end MathProofs.SequentialRobustLearning
