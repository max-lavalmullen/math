import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_78 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_78_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 0] ![40, 32, 16, 16] sharpLeaf26_78 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 0, 0] ![40, 32, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_77 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_77_ok : tree19 sharpRay26 (1 : ℤ) ![40, 16, 0, 0] ![48, 32, 16, 16] sharpLeaf26_77 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 16, 0, 0] ![48, 32, 16, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_53_2 : GridTree := .split 0 40 sharpLeaf26_78 sharpLeaf26_77
theorem sharpSub26_53_2_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 0] ![48, 32, 16, 16] sharpSub26_53_2 := by
  change (![32, 16, 0, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 16, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 0] (Function.update ![48, 32, 16, 16] (0 : I) 40) sharpLeaf26_78 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 0] (0 : I) 40) ![48, 32, 16, 16] sharpLeaf26_77
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 16] : IV) (0 : I) 40 = ![40, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_78_ok
  · have eq : Function.update (![32, 16, 0, 0] : IV) (0 : I) 40 = ![40, 16, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_77_ok

end MathProofs.ConcaveCoverage.Box
