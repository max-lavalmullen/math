import MathProofs.ThreeWiseEquality.R27Part00

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def strictTree27 : GridTree := isoLeaf27_0
theorem strictTree27_ok : tree7 strictRay27 (-1 : ℤ) (fun _ => 0) (fun _ => 64) strictTree27 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact isoLeaf27_0_ok
#print axioms strictTree27_ok

end MathProofs.ConcaveCoverage.Box
