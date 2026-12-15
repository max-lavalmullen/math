import MathProofs.ThreeWiseEquality.R35Part00

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def strictTree35 : GridTree := isoSub35_0_26
theorem strictTree35_ok : tree7 strictRay35 (-1 : ℤ) (fun _ => 0) (fun _ => 64) strictTree35 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact isoSub35_0_26_ok
#print axioms strictTree35_ok

end MathProofs.ConcaveCoverage.Box
