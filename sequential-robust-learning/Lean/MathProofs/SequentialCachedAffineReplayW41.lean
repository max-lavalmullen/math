import MathProofs.SequentialCachedMemoReplayW41
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1800000

structure ShiftAffineCachedW41 where
  u : DyadicBox
  au : DyadicBox
  bu : DyadicBox
  twiceU : DyadicBox
deriving DecidableEq

def shiftAffineDataW41 (A B U : DyadicBox) : ShiftAffineCachedW41 :=
  ⟨U,A.mul U,B.mul U,(integer 2).mul U⟩

def affOraclePosW41 (eval : DyadicBox → Option DyadicBox) (AU Y : DyadicBox) : Option DyadicBox := do
  let R ← eval ((AU.mul Y).neg)
  pure ((ratio 1 2).mul (zeroRatioBox R (integer 0)))

def affForecastW41 (eval : DyadicBox → Option DyadicBox) (BU Y K : DyadicBox) :
    Option DyadicBox :=
  (eval ((BU.mul Y).neg)).map (fun r ↦ (zeroRatioBox r K).divInt 2)

def affRiskBranchW41 (eval : DyadicBox → Option DyadicBox)
    (T : ShiftAffineCachedW41) (Y K : DyadicBox) : Option DyadicBox := do
  let V := absBoxRiskW38 Y
  let O ← affOraclePosW41 eval T.au V
  let D ← affForecastW41 eval T.bu V K
  pure ((O.sub D).squareBox)

theorem affRiskBranch_eq_w41 (eval : DyadicBox → Option DyadicBox) (A B U Y K : DyadicBox) :
    affRiskBranchW41 eval (shiftAffineDataW41 A B U) Y K =
    shiftRiskBranchHoistW40 eval A B U Y K := rfl

def shiftRiskNodeAffineW41 (T : ShiftAffineCachedW41) (K : DyadicBox) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let P ← affRiskBranchW41 MemoLatticeW41.memoExp T (C.z.add T.au) K
  let Q ← affRiskBranchW41 MemoLatticeW41.memoExp T (C.z.neg.add T.au) K
  let D := (T.twiceU.mul C.gaussian).mul (P.add Q)
  some (C.weight.mul D)

theorem shiftRiskNodeAffine_eq_w41 (A B U K : DyadicBox) (C : ShiftObsCachedW40) :
    shiftRiskNodeAffineW41 (shiftAffineDataW41 A B U) K C = shiftRiskNodeMemoW41 A B U K C := rfl

def shiftRiskChunkAffineW41 (U : ShiftAffineCachedW41) (K : DyadicBox)
    (T : ShiftRiskObsW38 → ShiftObsCachedW40) (j : Fin 13) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftRiskNodeAffineW41 U K (T q)) (shiftRiskObsPanelW38 j)

theorem shiftRiskChunkAffine_eq_w41 (A B U K : DyadicBox) (T : ShiftRiskObsW38 → ShiftObsCachedW40)
    (j : Fin 13) :
    shiftRiskChunkAffineW41 (shiftAffineDataW41 A B U) K T j =
    shiftRiskChunkCacheW40 A B U K T j :=
  (show shiftRiskChunkAffineW41 (shiftAffineDataW41 A B U) K T j =
    shiftRiskChunkMemoW41 A B U K T j from rfl).trans (shiftRiskChunkMemo_eq_w41 A B U K T j)

def affSignedForecastW41 (eval : DyadicBox → Option DyadicBox) (BU Z K : DyadicBox) :
    Option DyadicBox :=
  if 0 ≤ Z.lo then affForecastW41 eval BU Z K
  else if Z.hi ≤ 0 then (affForecastW41 eval BU Z.neg K).map DyadicBox.neg
  else do
    let l ← affForecastW41 eval BU Z.neg.clampNonneg K
    let r ← affForecastW41 eval BU Z.clampNonneg K
    pure (l.neg.hull r)

theorem affSignedForecast_eq_w41 (eval : DyadicBox → Option DyadicBox) (B U Z K : DyadicBox) :
    affSignedForecastW41 eval (B.mul U) Z K = signedForecastHoistW40 eval B U Z K := rfl

def shiftHighStateNodeAffineW41 (T : ShiftAffineCachedW41) (K : DyadicBox) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let p ← affSignedForecastW41 MemoLatticeW41.memoExp T.bu (C.z.add T.au) K
  let q ← affSignedForecastW41 MemoLatticeW41.memoExp T.bu (C.z.neg.add T.au) K
  let h := ratio 1 2
  some (C.weight.mul ((T.twiceU.mul C.gaussian).mul
    (((h.sub p).squareBox).add ((h.sub q).squareBox))))

def shiftHighStateChunkAffineW41 (U : ShiftAffineCachedW41) (K : DyadicBox)
    (T : ShiftObsW38 → ShiftObsCachedW40) (j : Fin 14) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftHighStateNodeAffineW41 U K (T q)) (shiftObsPanelW38 j)

theorem shiftHighStateChunkAffine_eq_w41 (A B U K : DyadicBox) (T : ShiftObsW38 → ShiftObsCachedW40)
    (j : Fin 14) :
    shiftHighStateChunkAffineW41 (shiftAffineDataW41 A B U) K T j =
      shiftHighStateChunkCacheW40 A B U K T j :=
  (show shiftHighStateChunkAffineW41 (shiftAffineDataW41 A B U) K T j =
    shiftHighStateChunkMemoW41 A B U K T j from rfl).trans (shiftHighStateChunkMemo_eq_w41 A B U K T j)

#print axioms shiftRiskChunkAffine_eq_w41
#print axioms shiftHighStateChunkAffine_eq_w41
end MathProofs.SequentialRobustLearning
