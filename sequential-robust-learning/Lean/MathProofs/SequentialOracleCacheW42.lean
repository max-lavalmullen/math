import MathProofs.SequentialOracleGridCertificateW39
import MathProofs.SequentialCachedAffineReplayW41

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2000000

def oracleCachedE_W42 (A : DyadicBox) : Option DyadicBox :=
  MemoLatticeW41.memoExp ((A.squareBox.divInt 2).neg)

def oracleCachedNodeW42 (A E : DyadicBox) (C : ShiftObsCachedW40) : Option DyadicBox := do
  let R ← MemoLatticeW41.memoExp (A.mul C.z).neg
  let H := (integer 1).add R.squareBox
  let D := ((integer 2).mul R).divPos H
  some (C.weight.mul ((C.gaussian.mul E).mul (D.squareBox.mul D)))

theorem oracleCachedNode_eq_w42 (A E : DyadicBox) (q : OracleObsW39) (C : ShiftObsCachedW40)
    (hE : oracleCachedE_W42 A = some E) (hC : shiftObsCachedAtW40 16 q = some C) :
    oracleShortNodeW39 A q = oracleCachedNodeW42 A E C := by
  obtain ⟨hz,hw,hg⟩ := shiftObsCachedAt_parts_w40 hC
  simp only [oracleCachedE_W42,MemoLatticeW41.memoExp_eq_w41] at hE
  unfold oracleShortNodeW39 dyadicOracleSechW39 oracleCachedNodeW42
  rw [←hz,←hw,hg,hE,MemoLatticeW41.memoExp_eq_w41]
  cases fineExpW38 (A.mul C.z).neg <;> rfl

def oracleCachedChunkW42 (A E : DyadicBox) (T : OracleObsW39 → ShiftObsCachedW40)
    (j : Fin 16) : Option DyadicBox :=
  sumBoxes (fun q ↦ oracleCachedNodeW42 A E (T q)) (oraclePrefixObsPanelW39 j)

private theorem sumBoxes_append_w42 {T : Type} (f : T → Option DyadicBox)
    (l r : List T) :
    sumBoxes f (l ++ r) = (do
      let a ← sumBoxes f l
      let b ← sumBoxes f r
      pure (a.add b)) := by
  induction l with
  | nil => cases hr : sumBoxes f r <;> simp [hr,sumBoxes,add,integer,point]
  | cons q l ih =>
    simp only [List.cons_append,sumBoxes,ih]
    cases hq : f q <;> cases hl : sumBoxes f l <;> cases hr : sumBoxes f r <;>
      simp [hq,hl,hr,add,Int.add_assoc]

theorem oracleCachedBox_eq_w42 (A E : DyadicBox) (T : OracleObsW39 → ShiftObsCachedW40)
    (hE : oracleCachedE_W42 A = some E) (hT : ∀ q, shiftObsCachedAtW40 16 q = some (T q)) :
    oracleShortBoxW39 A = sumBoxes (oracleCachedChunkW42 A E T) (List.finRange 16) := by
  unfold oracleShortBoxW39 quadNodes
  have he : oracleShortNodeW39 A = fun q ↦ oracleCachedNodeW42 A E (T q) :=
    funext fun q ↦ oracleCachedNode_eq_w42 A E q (T q) hE (hT q)
  rw [he]
  -- Reduce the product into its panel blocks without evaluating the nodes.
  generalize List.finRange 16 = panels
  induction panels with
  | nil => rfl
  | cons j js ih =>
    change sumBoxes _ ((((List.finRange 10).product [false,true]).map (Prod.mk j)) ++
      js.product ((List.finRange 10).product [false,true])) = _
    rw [sumBoxes_append_w42,ih]
    rfl

#print axioms oracleCachedBox_eq_w42
end MathProofs.SequentialRobustLearning
