import MathProofs.ThreeWiseSharp.R7Part00

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def sharpTree7 : GridTree := sharpSub7_0_12
theorem sharpTree7_ok : tree19 sharpRay7 (0 : ℤ) (fun _ => 0) (fun _ => 64) sharpTree7 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact sharpSub7_0_12_ok
#print axioms sharpTree7_ok

end MathProofs.ConcaveCoverage.Box
