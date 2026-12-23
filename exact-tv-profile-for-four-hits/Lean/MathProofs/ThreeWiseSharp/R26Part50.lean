import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_95 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_95_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 0] ![40, 16, 32, 16] sharpLeaf26_95 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 16, 0] ![40, 16, 32, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_94 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_94_ok : tree19 sharpRay26 (1 : ℤ) ![40, 0, 16, 0] ![48, 16, 32, 16] sharpLeaf26_94 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 0, 16, 0] ![48, 16, 32, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_50_2 : GridTree := .split 0 40 sharpLeaf26_95 sharpLeaf26_94
theorem sharpSub26_50_2_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 0] ![48, 16, 32, 16] sharpSub26_50_2 := by
  change (![32, 0, 16, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 0] (Function.update ![48, 16, 32, 16] (0 : I) 40) sharpLeaf26_95 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 16, 0] (0 : I) 40) ![48, 16, 32, 16] sharpLeaf26_94
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 16] : IV) (0 : I) 40 = ![40, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_95_ok
  · have eq : Function.update (![32, 0, 16, 0] : IV) (0 : I) 40 = ![40, 0, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_94_ok

end MathProofs.ConcaveCoverage.Box
