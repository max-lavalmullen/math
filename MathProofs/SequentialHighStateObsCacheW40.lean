import MathProofs.SequentialShiftObsCacheW40
import MathProofs.SequentialShiftStateReplayBaseW38
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1600000

def signedForecastHoistW40 (eval : DyadicBox → Option DyadicBox) (B U Z K : DyadicBox) :
    Option DyadicBox :=
  if 0 ≤ Z.lo then riskForecastWithCoeffW40 eval B U Z K
  else if Z.hi ≤ 0 then (riskForecastWithCoeffW40 eval B U Z.neg K).map DyadicBox.neg
  else do
    let l ← riskForecastWithCoeffW40 eval B U Z.neg.clampNonneg K
    let r ← riskForecastWithCoeffW40 eval B U Z.clampNonneg K
    pure (l.neg.hull r)

theorem signedForecast_hoist_eq_w40 (eval : DyadicBox → Option DyadicBox) (B W U Z K : DyadicBox)
    (hK : shiftRiskForecastCoeffW40 eval B W U = some K) :
    signedForecast eval B W U Z = signedForecastHoistW40 eval B U Z K := by
  unfold signedForecast signedForecastHoistW40
  simp only [riskForecast_hoist_eq_w40 eval B W U _ K hK]

def shiftHighStateTimeBoxW40 (p : ShiftTimeW38) : DyadicBox := ratBox (quadNodeQ 0 1 36 p)
def shiftHighStateCoeffAtW40 (B W : DyadicBox) (p : ShiftTimeW38) : Option DyadicBox :=
  shiftRiskForecastCoeffW40 fineExpW38 B W (shiftHighStateTimeBoxW40 p)

def shiftHighStateNodeCachedW40 (A B U K : DyadicBox) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let p ← signedForecastHoistW40 fineExpW38 B U (C.z.add (A.mul U)) K
  let q ← signedForecastHoistW40 fineExpW38 B U (C.z.neg.add (A.mul U)) K
  let h := ratio 1 2
  some (C.weight.mul ((((integer 2).mul U).mul C.gaussian).mul
    (((h.sub p).squareBox).add ((h.sub q).squareBox))))

theorem shiftHighStateNodeCache_eq_w40 {q : ShiftObsW38} {C : ShiftObsCachedW40}
    (h : shiftObsCachedAtW40 14 q = some C) (A B W K : DyadicBox) (p : ShiftTimeW38)
    (hK : shiftHighStateCoeffAtW40 B W p = some K) :
    shiftHighStateNodeCachedW40 A B (shiftHighStateTimeBoxW40 p) K C = shiftQuadNodeW38 A B W p q := by
  obtain ⟨hZ,hW,hG⟩ := shiftObsCachedAt_parts_w40 h
  unfold shiftHighStateNodeCachedW40 shiftQuadNodeW38 shiftedStateCellCore
  change _ = (do
    let f ← signedForecast fineExpW38 B W (shiftHighStateTimeBoxW40 p)
      ((ratBox (quadNodeQ 0 6 14 q)).add (A.mul (shiftHighStateTimeBoxW40 p)))
    let g ← signedForecast fineExpW38 B W (shiftHighStateTimeBoxW40 p)
      ((ratBox (quadNodeQ 0 6 14 q)).neg.add (A.mul (shiftHighStateTimeBoxW40 p)))
    let F ← fastPhi fineExpW38 (ratBox (quadNodeQ 0 6 14 q))
    pure ((((integer 2).mul (shiftHighStateTimeBoxW40 p)).mul F).mul
      (((ratio 1 2).sub f).squareBox.add ((ratio 1 2).sub g).squareBox)) : Option DyadicBox).map
        (fun D ↦ (ratBox (quadWeightQ 0 6 14 q)).mul D)
  rw [←hZ,←hW,hG]
  simp only [signedForecast_hoist_eq_w40 fineExpW38 B W (shiftHighStateTimeBoxW40 p) _ K hK]
  cases hp : signedForecastHoistW40 fineExpW38 B (shiftHighStateTimeBoxW40 p)
    (C.z.add (A.mul (shiftHighStateTimeBoxW40 p))) K <;> simp [hp]

def shiftHighStateChunkCacheW40 (A B U K : DyadicBox) (T : ShiftObsW38 → ShiftObsCachedW40)
    (j : Fin 14) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftHighStateNodeCachedW40 A B U K (T q)) (shiftObsPanelW38 j)

theorem shiftHighStateChunkCache_eq_w40 (A B W K : DyadicBox) (p : ShiftTimeW38)
    (j : Fin 14) (T : ShiftObsW38 → ShiftObsCachedW40)
    (hT : ∀ q, shiftObsCachedAtW40 14 q = some (T q))
    (hK : shiftHighStateCoeffAtW40 B W p = some K) :
    shiftQuadChunkW38 A B W p j =
      shiftHighStateChunkCacheW40 A B (shiftHighStateTimeBoxW40 p) K T j := by
  unfold shiftQuadChunkW38 shiftHighStateChunkCacheW40
  congr 1
  funext q
  exact (shiftHighStateNodeCache_eq_w40 (hT q) A B W K p hK).symm

#print axioms shiftHighStateChunkCache_eq_w40
end MathProofs.SequentialRobustLearning
