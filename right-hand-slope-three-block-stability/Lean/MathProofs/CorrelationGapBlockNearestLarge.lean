import MathProofs.CorrelationGapBlockNearestSizes
import MathProofs.CorrelationGapBlockStabilityLarge00
import MathProofs.CorrelationGapBlockStabilityLarge01
import MathProofs.CorrelationGapBlockStabilityLarge02
import MathProofs.CorrelationGapBlockStabilityLarge03
import MathProofs.CorrelationGapBlockStabilityLarge04
import MathProofs.CorrelationGapBlockStabilityLarge05
import MathProofs.CorrelationGapBlockStabilityLarge06
import MathProofs.CorrelationGapBlockStabilityLarge07
import MathProofs.CorrelationGapBlockStabilityLarge08
import MathProofs.CorrelationGapBlockStabilityLarge09
import MathProofs.CorrelationGapBlockStabilityLarge10
import MathProofs.CorrelationGapBlockStabilityLarge11
import MathProofs.CorrelationGapBlockStabilityLarge12
import MathProofs.CorrelationGapBlockStabilityLarge13
import MathProofs.CorrelationGapBlockStabilityLarge14
import MathProofs.CorrelationGapBlockStabilityLarge15
import MathProofs.CorrelationGapBlockStabilityLarge16
import MathProofs.CorrelationGapBlockStabilityLarge17
import MathProofs.CorrelationGapBlockStabilityLarge18
import MathProofs.CorrelationGapBlockStabilityLarge19
import MathProofs.CorrelationGapBlockStabilityLarge20
namespace MathProofs.CorrelationGapBlockGridReduction
open CertPoly
noncomputable section
set_option maxHeartbeats 0
def largeK (r:Fin 21)(n:ℕ):ℝ:=
  if r=0 then Stability00.sharpK n else
  if r=1 then Stability01.sharpK n else
  if r=2 then Stability02.sharpK n else
  if r=3 then Stability03.sharpK n else
  if r=4 then Stability04.sharpK n else
  if r=5 then Stability05.sharpK n else
  if r=6 then Stability06.sharpK n else
  if r=7 then Stability07.sharpK n else
  if r=8 then Stability08.sharpK n else
  if r=9 then Stability09.sharpK n else
  if r=10 then Stability10.sharpK n else
  if r=11 then Stability11.sharpK n else
  if r=12 then Stability12.sharpK n else
  if r=13 then Stability13.sharpK n else
  if r=14 then Stability14.sharpK n else
  if r=15 then Stability15.sharpK n else
  if r=16 then Stability16.sharpK n else
  if r=17 then Stability17.sharpK n else
  if r=18 then Stability18.sharpK n else
  if r=19 then Stability19.sharpK n else
  if r=20 then Stability20.sharpK n else
  0
theorem large_nearest (r:Fin 21)(n:ℕ):SharpNearest (largeL r n) (largeK r n):=by
  fin_cases r
  · exact sharp_nearest_from_fixed (Stability00.sharpK n) (basisMass (Stability00.c n) (Stability00.w n)) (Stability00.sharp_stability n) (Stability00.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability01.sharpK n) (basisMass (Stability01.c n) (Stability01.w n)) (Stability01.sharp_stability n) (Stability01.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability02.sharpK n) (basisMass (Stability02.c n) (Stability02.w n)) (Stability02.sharp_stability n) (Stability02.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability03.sharpK n) (basisMass (Stability03.c n) (Stability03.w n)) (Stability03.sharp_stability n) (Stability03.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability04.sharpK n) (basisMass (Stability04.c n) (Stability04.w n)) (Stability04.sharp_stability n) (Stability04.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability05.sharpK n) (basisMass (Stability05.c n) (Stability05.w n)) (Stability05.sharp_stability n) (Stability05.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability06.sharpK n) (basisMass (Stability06.c n) (Stability06.w n)) (Stability06.sharp_stability n) (Stability06.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability07.sharpK n) (basisMass (Stability07.c n) (Stability07.w n)) (Stability07.sharp_stability n) (Stability07.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability08.sharpK n) (basisMass (Stability08.c n) (Stability08.w n)) (Stability08.sharp_stability n) (Stability08.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability09.sharpK n) (basisMass (Stability09.c n) (Stability09.w n)) (Stability09.sharp_stability n) (Stability09.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability10.sharpK n) (basisMass (Stability10.c n) (Stability10.w n)) (Stability10.sharp_stability n) (Stability10.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability11.sharpK n) (basisMass (Stability11.c n) (Stability11.w n)) (Stability11.sharp_stability n) (Stability11.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability12.sharpK n) (basisMass (Stability12.c n) (Stability12.w n)) (Stability12.sharp_stability n) (Stability12.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability13.sharpK n) (basisMass (Stability13.c n) (Stability13.w n)) (Stability13.sharp_stability n) (Stability13.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability14.sharpK n) (basisMass (Stability14.c n) (Stability14.w n)) (Stability14.sharp_stability n) (Stability14.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability15.sharpK n) (basisMass (Stability15.c n) (Stability15.w n)) (Stability15.sharp_stability n) (Stability15.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability16.sharpK n) (basisMass (Stability16.c n) (Stability16.w n)) (Stability16.sharp_stability n) (Stability16.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability17.sharpK n) (basisMass (Stability17.c n) (Stability17.w n)) (Stability17.sharp_stability n) (Stability17.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability18.sharpK n) (basisMass (Stability18.c n) (Stability18.w n)) (Stability18.sharp_stability n) (Stability18.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability19.sharpK n) (basisMass (Stability19.c n) (Stability19.w n)) (Stability19.sharp_stability n) (Stability19.optimal_basis n)
  · exact sharp_nearest_from_fixed (Stability20.sharpK n) (basisMass (Stability20.c n) (Stability20.w n)) (Stability20.sharp_stability n) (Stability20.optimal_basis n)
#print axioms large_nearest
end
end MathProofs.CorrelationGapBlockGridReduction
