import MathProofs.ThreeWiseSharp.R35Part00
import MathProofs.ThreeWiseSharp.R35Part01

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpJoin35_0 : GridTree := .split 0 32 sharpSub35_0_18 sharpSub35_1_10
theorem sharpJoin35_0_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] sharpJoin35_0 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) sharpSub35_0_18 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] sharpSub35_1_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_18_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_1_10_ok

def sharpTree35 : GridTree := sharpJoin35_0
theorem sharpTree35_ok : tree19 sharpRay35 (-1 : ℤ) (fun _ => 0) (fun _ => 64) sharpTree35 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact sharpJoin35_0_ok
#print axioms sharpTree35_ok

end MathProofs.ConcaveCoverage.Box
