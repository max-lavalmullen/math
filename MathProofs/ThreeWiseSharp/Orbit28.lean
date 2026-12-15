import MathProofs.ThreeWiseSharp.R28Part00

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def sharpTree28 : GridTree := sharpSub28_0_14
theorem sharpTree28_ok : tree19 sharpRay28 (1 : ℤ) (fun _ => 0) (fun _ => 64) sharpTree28 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact sharpSub28_0_14_ok
#print axioms sharpTree28_ok

end MathProofs.ConcaveCoverage.Box
