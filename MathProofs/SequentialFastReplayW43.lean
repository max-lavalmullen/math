import MathProofs.SequentialCachedAffineReplayW41
import MathProofs.SequentialDyadicFastArithmeticW43
import MathProofs.SequentialHybridRowReplayW41

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def fastRiskOracleW43 (AU Y : DyadicBox) : Option DyadicBox := do
  let R ← memoExpOneSideW43 (mulFastLeftW43 AU Y).neg
  pure (divHalfFastW43 (zeroRatioBox R (integer 0)))

def fastForecastW43 (BU Y K : DyadicBox) : Option DyadicBox :=
  (memoExpOneSideW43 (mulFastLeftW43 BU Y).neg).map (fun R ↦ (zeroRatioBox R K).divInt 2)

def fastRiskBranchW43 (T : ShiftAffineCachedW41) (Y K : DyadicBox) : Option DyadicBox := do
  let V := absBoxRiskW38 Y
  let O ← fastRiskOracleW43 T.au V
  let D ← fastForecastW43 T.bu V K
  pure (exactSquareFastW43 (O.sub D))

def shiftRiskNodeFastW43 (T : ShiftAffineCachedW41) (K : DyadicBox) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let P ← fastRiskBranchW43 T (C.z.add T.au) K
  let Q ← fastRiskBranchW43 T (C.z.neg.add T.au) K
  some (mulFastLeftW43 C.weight (mulFastLeftW43
    (mulFastLeftW43 T.twiceU C.gaussian) (P.add Q)))

theorem shiftRiskNodeFast_eq_w43 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : ShiftObsCachedW40) :
    shiftRiskNodeFastW43 T K C = shiftRiskNodeAffineW41 T K C := by
  simp only [shiftRiskNodeFastW43,shiftRiskNodeAffineW41,fastRiskBranchW43,affRiskBranchW41,
    fastRiskOracleW43,affOraclePosW41,fastForecastW43,affForecastW41,
    mulFastLeft_eq_w43,memoExpOneSide_eq_w41,divHalfFast_eq_w43,exactSquareFast_eq_w43]

def shiftRiskChunkFastW43 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : ShiftRiskObsW38 → ShiftObsCachedW40) (j : Fin 13) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftRiskNodeFastW43 T K (C q)) (shiftRiskObsPanelW38 j)

theorem shiftRiskChunkFast_eq_w43 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : ShiftRiskObsW38 → ShiftObsCachedW40) (j : Fin 13) :
    shiftRiskChunkFastW43 T K C j = shiftRiskChunkAffineW41 T K C j := by
  unfold shiftRiskChunkFastW43 shiftRiskChunkAffineW41
  simp only [shiftRiskNodeFast_eq_w43]

def signedForecastFastW43 (BU Z K : DyadicBox) : Option DyadicBox :=
  if 0 ≤ Z.lo then fastForecastW43 BU Z K
  else if Z.hi ≤ 0 then (fastForecastW43 BU Z.neg K).map DyadicBox.neg
  else do
    let l ← fastForecastW43 BU Z.neg.clampNonneg K
    let r ← fastForecastW43 BU Z.clampNonneg K
    pure (l.neg.hull r)

theorem signedForecastFast_eq_w43 (BU Z K : DyadicBox) :
    signedForecastFastW43 BU Z K = affSignedForecastW41 MemoLatticeW41.memoExp BU Z K := by
  simp only [signedForecastFastW43,affSignedForecastW41,fastForecastW43,affForecastW41,
    mulFastLeft_eq_w43,memoExpOneSide_eq_w41]

def shiftHighStateNodeFastW43 (T : ShiftAffineCachedW41) (K : DyadicBox) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let p ← signedForecastFastW43 T.bu (C.z.add T.au) K
  let q ← signedForecastFastW43 T.bu (C.z.neg.add T.au) K
  let h := ratio 1 2
  some (mulFastLeftW43 C.weight (mulFastLeftW43 (mulFastLeftW43 T.twiceU C.gaussian)
    ((exactSquareFastW43 (h.sub p)).add (exactSquareFastW43 (h.sub q)))))

def shiftHighStateChunkFastW43 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : ShiftObsW38 → ShiftObsCachedW40) (j : Fin 14) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftHighStateNodeFastW43 T K (C q)) (shiftObsPanelW38 j)

theorem shiftHighStateChunkFast_eq_w43 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : ShiftObsW38 → ShiftObsCachedW40) (j : Fin 14) :
    shiftHighStateChunkFastW43 T K C j = shiftHighStateChunkAffineW41 T K C j := by
  simp only [shiftHighStateChunkFastW43,shiftHighStateChunkAffineW41,shiftHighStateNodeFastW43,
    shiftHighStateNodeAffineW41,signedForecastFast_eq_w43,mulFastLeft_eq_w43,
    exactSquareFast_eq_w43]

structure FixedAffineW43 where
  u : DyadicBox
  au : DyadicBox
  bu : DyadicBox
  coeff : DyadicBox
deriving DecidableEq

def fixedAffineDataW43 (A B U : DyadicBox) : FixedAffineW43 :=
  ⟨U,A.mul U,B.mul U,B.mul (U.squareBox.mul U)⟩

def fixedBranchFastW43 (K BU Y : DyadicBox) : Option DyadicBox := do
  let V ← memoExpOneSideW43 (mulFastLeftW43 BU Y)
  dyadicTightNormW40 K V

def fixedNodeFastW43 (K : DyadicBox) (T : FixedAffineW43) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let P ← fixedBranchFastW43 K T.bu (C.z.add T.au)
  let N ← fixedBranchFastW43 K T.bu (C.z.neg.add T.au)
  let coeff := mulFastLeftW43 (mulFastLeftW43 (mulFastLeftW43 T.u C.z) C.gaussian) T.coeff
  some (mulFastLeftW43 C.weight (mulFastLeftW43 coeff (P.sub N)))

theorem fixedNodeFast_eq_w43 (A B K U : DyadicBox) (C : ShiftObsCachedW40) :
    fixedNodeFastW43 K (fixedAffineDataW43 A B U) C = shiftFixedNodeCacheW40 A B K U C := by
  simp only [fixedNodeFastW43,fixedAffineDataW43,fixedBranchFastW43,shiftFixedNodeCacheW40,
    dyadicNormBranchW40,memoExpOneSide_eq_w38,mulFastLeft_eq_w43]

def fixedOldNodeFastW43 (B W : DyadicBox) (T : FixedAffineW43) (C : ShiftObsCachedW40) :
    Option DyadicBox := do
  let P ← dyadicFixedStateWeightW39 memoExpOneSideW43 B W T.u (C.z.add T.au)
  let N ← dyadicFixedStateWeightW39 memoExpOneSideW43 B W T.u (C.z.neg.add T.au)
  some (mulFastLeftW43 C.weight (mulFastLeftW43
    (mulFastLeftW43 (mulFastLeftW43 T.u C.z) C.gaussian) (P.sub N)))

theorem fixedOldNodeFast_eq_w43 (A B W : DyadicBox) (p : ShiftFixedTimeW39)
    (q : ShiftFixedObsW39) (C : ShiftObsCachedW40)
    (h : shiftObsCachedAtW40 14 q = some C) :
    fixedOldNodeFastW43 B W (fixedAffineDataW43 A B (shiftFixedBoxTimeW40 p)) C =
    shiftFixedNodeW39 A B W p q := by
  obtain ⟨hz,hw,hg⟩ := shiftObsCachedAt_parts_w40 h
  unfold shiftFixedNodeW39 dyadicShiftedFixedFirstW39
  rw [←hz,←hw,hg]
  unfold fixedOldNodeFastW43 fixedAffineDataW43 shiftFixedBoxTimeW40
  simp only [memoExpOneSide_eq_w38,mulFastLeft_eq_w43]
  cases dyadicFixedStateWeightW39 fineExpW38 B W (ratBox (quadNodeQ 0 1 36 p))
    (C.z.add (A.mul (ratBox (quadNodeQ 0 1 36 p)))) <;>
    cases dyadicFixedStateWeightW39 fineExpW38 B W (ratBox (quadNodeQ 0 1 36 p))
      (C.z.neg.add (A.mul (ratBox (quadNodeQ 0 1 36 p)))) <;> rfl

def hybridChunkFastW43 (B W K : DyadicBox) (T : FixedAffineW43)
    (choose : ShiftFixedObsW39 → Bool) (j : Fin 14) : Option DyadicBox :=
  sumBoxes (fun q ↦ if choose q then fixedNodeFastW43 K T (ObsCacheN14W40.table q)
    else fixedOldNodeFastW43 B W T (ObsCacheN14W40.table q)) (shiftFixedObsPanelW39 j)

theorem hybridChunkFast_eq_w43 (A B W K : DyadicBox) (p : ShiftFixedTimeW39)
    (choose : ShiftFixedObsW39 → Bool) (j : Fin 14) :
    hybridChunkFastW43 B W K (fixedAffineDataW43 A B (shiftFixedBoxTimeW40 p)) choose j =
    shiftFixedHybridChunkW40 A B W K p ObsCacheN14W40.table choose j := by
  unfold hybridChunkFastW43 shiftFixedHybridChunkW40
  congr 1
  funext q
  unfold shiftFixedHybridNodeW40
  rw [fixedNodeFast_eq_w43, fixedOldNodeFast_eq_w43 A B W p q _ (ObsCacheN14W40.all_cached q)]

#print axioms shiftRiskChunkFast_eq_w43
#print axioms shiftHighStateChunkFast_eq_w43
#print axioms hybridChunkFast_eq_w43
end MathProofs.SequentialRobustLearning
