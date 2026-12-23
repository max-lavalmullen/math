import MathProofs.ThreeWiseSharp.R25Part00
import MathProofs.ThreeWiseSharp.R25Part01
import MathProofs.ThreeWiseSharp.R25Part02
import MathProofs.ThreeWiseSharp.R25Part03

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpJoin25_0 : GridTree := .split 1 32 sharpSub25_0_12 sharpSub25_1_24
theorem sharpJoin25_0_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] sharpJoin25_0 := by
  change (![0, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) sharpSub25_0_12 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] sharpSub25_1_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_0_12_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_24_ok

def sharpJoin25_1 : GridTree := .split 1 32 sharpSub25_2_24 sharpSub25_3_24
theorem sharpJoin25_1_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] sharpJoin25_1 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) sharpSub25_2_24 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] sharpSub25_3_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_24_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_24_ok

def sharpJoin25_2 : GridTree := .split 0 32 sharpJoin25_0 sharpJoin25_1
theorem sharpJoin25_2_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] sharpJoin25_2 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) sharpJoin25_0 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] sharpJoin25_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin25_0_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin25_1_ok

def sharpTree25 : GridTree := sharpJoin25_2
theorem sharpTree25_ok : tree19 sharpRay25 (2 : ℤ) (fun _ => 0) (fun _ => 64) sharpTree25 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact sharpJoin25_2_ok
#print axioms sharpTree25_ok

end MathProofs.ConcaveCoverage.Box
