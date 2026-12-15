import MathProofs.ThreeWiseEquality.R28Part00

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def strictTree28 : GridTree := isoSub28_0_12
theorem strictTree28_ok : tree7 strictRay28 (1 : ℤ) (fun _ => 0) (fun _ => 64) strictTree28 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact isoSub28_0_12_ok
#print axioms strictTree28_ok

end MathProofs.ConcaveCoverage.Box
