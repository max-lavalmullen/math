import MathProofs.ThreeWiseSharp.R27Part00

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def sharpTree27 : GridTree := sharpLeaf27_0
theorem sharpTree27_ok : tree19 sharpRay27 (-1 : ℤ) (fun _ => 0) (fun _ => 64) sharpTree27 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact sharpLeaf27_0_ok
#print axioms sharpTree27_ok

end MathProofs.ConcaveCoverage.Box
