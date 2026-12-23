import MathProofs.ThreeWiseEquality.R7Part00

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def strictTree7 : GridTree := isoSub7_0_12
theorem strictTree7_ok : tree7 strictRay7 (0 : ℤ) (fun _ => 0) (fun _ => 64) strictTree7 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact isoSub7_0_12_ok
#print axioms strictTree7_ok

end MathProofs.ConcaveCoverage.Box
