import MathProofs.SequentialShiftRiskHoistW40
import MathProofs.SequentialDyadicShiftFixedFastRuleW40
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1600000

structure ShiftObsCachedW40 where
  z : DyadicBox
  weight : DyadicBox
  gaussian : DyadicBox
deriving DecidableEq

def shiftObsCachedAtW40 (n : ℕ) (q : QNode n) : Option ShiftObsCachedW40 := do
  let Z := ratBox (quadNodeQ 0 6 n q)
  let G ← fastPhi fineExpW38 Z
  some ⟨Z, ratBox (quadWeightQ 0 6 n q), G⟩

theorem shiftObsCachedAt_parts_w40 {n : ℕ} {q : QNode n} {C : ShiftObsCachedW40}
    (h : shiftObsCachedAtW40 n q = some C) :
    C.z = ratBox (quadNodeQ 0 6 n q) ∧ C.weight = ratBox (quadWeightQ 0 6 n q) ∧
    fastPhi fineExpW38 C.z = some C.gaussian := by
  unfold shiftObsCachedAtW40 at h
  cases hg : fastPhi fineExpW38 (ratBox (quadNodeQ 0 6 n q)) with
  | none => simp [hg] at h
  | some G =>
    have H : ⟨ratBox (quadNodeQ 0 6 n q),ratBox (quadWeightQ 0 6 n q),G⟩ = C :=
      Option.some.inj (by simpa [hg] using h)
    simp only [←H,hg,and_self]

def shiftRiskNodeCacheW40 (A B U K : DyadicBox) (C : ShiftObsCachedW40) : Option DyadicBox := do
  let P ← shiftRiskBranchHoistW40 fineExpW38 A B U (C.z.add (A.mul U)) K
  let Q ← shiftRiskBranchHoistW40 fineExpW38 A B U (C.z.neg.add (A.mul U)) K
  let D := (((integer 2).mul U).mul C.gaussian).mul (P.add Q)
  some (C.weight.mul D)

theorem shiftRiskNodeCache_eq_w40 {q : ShiftRiskObsW38} {C : ShiftObsCachedW40}
    (h : shiftObsCachedAtW40 13 q = some C) (A B U K : DyadicBox) :
    shiftRiskNodeCacheW40 A B U K C = shiftRiskNodeHoistW40 A B U K q := by
  obtain ⟨hZ,hW,hG⟩ := shiftObsCachedAt_parts_w40 h
  unfold shiftRiskNodeCacheW40 shiftRiskNodeHoistW40 shiftRiskCoreHoistW40
  rw [←hZ,←hW,hG]
  cases hp : shiftRiskBranchHoistW40 fineExpW38 A B U (C.z.add (A.mul U)) K <;> simp [hp]

def shiftRiskChunkCacheW40 (A B U K : DyadicBox) (T : ShiftRiskObsW38 → ShiftObsCachedW40)
    (j : Fin 13) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftRiskNodeCacheW40 A B U K (T q)) (shiftRiskObsPanelW38 j)

theorem shiftRiskChunkCache_eq_w40 (A B W K : DyadicBox) (p : ShiftRiskTimeW38)
    (j : Fin 13) (T : ShiftRiskObsW38 → ShiftObsCachedW40)
    (hT : ∀ q, shiftObsCachedAtW40 13 q = some (T q))
    (hK : shiftRiskCoeffAtW40 B W p = some K) :
    shiftRiskQuadChunkW38 A B W p j =
      shiftRiskChunkCacheW40 A B (shiftRiskTimeBoxW40 p) K T j := by
  rw [shiftRiskChunk_hoist_eq_w40 A B W K p j hK]
  unfold shiftRiskChunkHoistW40 shiftRiskChunkCacheW40
  congr 1
  funext q
  exact (shiftRiskNodeCache_eq_w40 (hT q) A B (shiftRiskTimeBoxW40 p) K).symm

def shiftFixedNodeCacheW40 (A B K U : DyadicBox) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let Z := C.z
  let T := A.mul U
  let BU := B.mul U
  let P ← dyadicNormBranchW40 fineExpW38 K BU (Z.add T)
  let N ← dyadicNormBranchW40 fineExpW38 K BU (Z.neg.add T)
  let coeff := ((U.mul Z).mul C.gaussian).mul (B.mul (U.squareBox.mul U))
  some (C.weight.mul (coeff.mul (P.sub N)))

theorem shiftFixedNodeCache_eq_w40 {q : ShiftFixedObsW39} {C : ShiftObsCachedW40}
    (h : shiftObsCachedAtW40 14 q = some C) (A B K U : DyadicBox) :
    shiftFixedNodeCacheW40 A B K U C = shiftFixedFastNodeW40 A B K U q := by
  obtain ⟨hZ,hW,hG⟩ := shiftObsCachedAt_parts_w40 h
  unfold shiftFixedNodeCacheW40 shiftFixedFastNodeW40 dyadicShiftFixedWithK_w40
  rw [←hZ,←hW,hG]
  cases hp : dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.add (A.mul U)) <;> simp [hp]

def shiftFixedChunkCacheW40 (A B K U : DyadicBox) (T : ShiftFixedObsW39 → ShiftObsCachedW40)
    (j : Fin 14) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftFixedNodeCacheW40 A B K U (T q)) (shiftFixedObsPanelW39 j)

theorem shiftFixedChunkCache_eq_w40 (A B K U : DyadicBox) (j : Fin 14)
    (T : ShiftFixedObsW39 → ShiftObsCachedW40)
    (hT : ∀ q, shiftObsCachedAtW40 14 q = some (T q)) :
    shiftFixedFastChunkW40 A B K U j = shiftFixedChunkCacheW40 A B K U T j := by
  unfold shiftFixedFastChunkW40 shiftFixedChunkCacheW40
  congr 1
  funext q
  exact (shiftFixedNodeCache_eq_w40 (hT q) A B K U).symm

#print axioms shiftRiskChunkCache_eq_w40
#print axioms shiftFixedChunkCache_eq_w40
end MathProofs.SequentialRobustLearning
