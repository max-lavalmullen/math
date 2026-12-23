import MathProofs.SequentialDyadicShiftRiskQuadratureW38
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1400000

def shiftRiskForecastCoeffW40 (eval : DyadicBox → Option DyadicBox) (B W U : DyadicBox) :
    Option DyadicBox := do
  let x := B.mul U
  let t ← eval ((x.mul x).divInt 2)
  if 0 < W.lo then some ((((integer 1).sub W).divPos W).mul t) else none

def riskForecastWithCoeffW40 (eval : DyadicBox → Option DyadicBox) (B U Z K : DyadicBox) :
    Option DyadicBox :=
  (eval (((B.mul U).mul Z).neg)).map (fun r ↦ (zeroRatioBox r K).divInt 2)

theorem riskForecast_hoist_eq_w40 (eval : DyadicBox → Option DyadicBox) (B W U Z K : DyadicBox)
    (hK : shiftRiskForecastCoeffW40 eval B W U = some K) :
    fastForecast eval B W U Z = riskForecastWithCoeffW40 eval B U Z K := by
  let T := (((B.mul U).mul (B.mul U)).divInt 2)
  unfold shiftRiskForecastCoeffW40 at hK
  unfold fastForecast riskForecastWithCoeffW40
  cases hT : eval T with
  | none => simp [T,hT] at hK
  | some D =>
    have ht : eval (((B.mul U).mul (B.mul U)).divInt 2) = some D := hT
    simp only [ht] at hK ⊢
    by_cases hw : 0 < W.lo
    · have hk : (((integer 1).sub W).divPos W).mul D = K := by
        simpa [hw] using hK
      rw [←hk]
      cases eval (((B.mul U).mul Z).neg) <;> simp [hw]
    · simp [hw] at hK

def shiftRiskBranchHoistW40 (eval : DyadicBox → Option DyadicBox) (A B U Y K : DyadicBox) :
    Option DyadicBox := do
  let m := absBoxRiskW38 Y
  let D ← oraclePosRiskW38 eval A U m
  let F ← riskForecastWithCoeffW40 eval B U m K
  pure ((D.sub F).squareBox)

theorem shiftRiskBranch_hoist_eq_w40 (eval : DyadicBox → Option DyadicBox) (A B W U Y K : DyadicBox)
    (hK : shiftRiskForecastCoeffW40 eval B W U = some K) :
    shiftRiskBranchW38 eval A B W U Y = shiftRiskBranchHoistW40 eval A B U Y K := by
  unfold shiftRiskBranchW38 shiftRiskBranchHoistW40
  dsimp only
  rw [riskForecast_hoist_eq_w40 eval B W U (absBoxRiskW38 Y) K hK]

def shiftRiskCoreHoistW40 (eval : DyadicBox → Option DyadicBox) (A B U Z K : DyadicBox) :
    Option DyadicBox := do
  let P ← shiftRiskBranchHoistW40 eval A B U (Z.add (A.mul U)) K
  let Q ← shiftRiskBranchHoistW40 eval A B U (Z.neg.add (A.mul U)) K
  let F ← fastPhi eval Z
  pure ((((integer 2).mul U).mul F).mul (P.add Q))

theorem shiftRiskCore_hoist_eq_w40 (eval : DyadicBox → Option DyadicBox) (A B W U Z K : DyadicBox)
    (hK : shiftRiskForecastCoeffW40 eval B W U = some K) :
    shiftRiskCoreW38 eval A B W U Z = shiftRiskCoreHoistW40 eval A B U Z K := by
  unfold shiftRiskCoreW38 shiftRiskCoreHoistW40
  rw [shiftRiskBranch_hoist_eq_w40 _ _ _ _ _ _ _ hK,shiftRiskBranch_hoist_eq_w40 _ _ _ _ _ _ _ hK]

def shiftRiskTimeBoxW40 (p : ShiftRiskTimeW38) : DyadicBox := ratBox (quadNodeQ 0 1 29 p)

def shiftRiskCoeffAtW40 (B W : DyadicBox) (p : ShiftRiskTimeW38) : Option DyadicBox :=
  shiftRiskForecastCoeffW40 fineExpW38 B W (shiftRiskTimeBoxW40 p)

def shiftRiskNodeHoistW40 (A B U K : DyadicBox) (q : ShiftRiskObsW38) : Option DyadicBox :=
  (shiftRiskCoreHoistW40 fineExpW38 A B U (ratBox (quadNodeQ 0 6 13 q)) K).map
    (fun D ↦ (ratBox (quadWeightQ 0 6 13 q)).mul D)

def shiftRiskChunkHoistW40 (A B U K : DyadicBox) (j : Fin 13) : Option DyadicBox :=
  sumBoxes (shiftRiskNodeHoistW40 A B U K) (shiftRiskObsPanelW38 j)

theorem shiftRiskChunk_hoist_eq_w40 (A B W K : DyadicBox) (p : ShiftRiskTimeW38) (j : Fin 13)
    (hk : shiftRiskCoeffAtW40 B W p = some K) :
    shiftRiskQuadChunkW38 A B W p j =
      shiftRiskChunkHoistW40 A B (shiftRiskTimeBoxW40 p) K j := by
  unfold shiftRiskQuadChunkW38 shiftRiskChunkHoistW40
  congr 1
  funext q
  unfold shiftRiskQuadNodeW38 shiftRiskNodeHoistW40
  exact congrArg (fun d ↦ d.map (fun D ↦ (ratBox (quadWeightQ 0 6 13 q)).mul D))
    (shiftRiskCore_hoist_eq_w40 _ _ _ _ (shiftRiskTimeBoxW40 p) _ K hk)

#print axioms shiftRiskChunk_hoist_eq_w40
end MathProofs.SequentialRobustLearning
