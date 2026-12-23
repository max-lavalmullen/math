import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_98 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_98_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 16, 16, 16] sharpLeaf26_98 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 16, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_97 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_97_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 16] ![40, 16, 16, 32] sharpLeaf26_97 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 0, 16] ![40, 16, 16, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_96 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_96_ok : tree19 sharpRay26 (1 : ℤ) ![40, 0, 0, 16] ![48, 16, 16, 32] sharpLeaf26_96 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 0, 0, 16] ![48, 16, 16, 32] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_49_3 : GridTree := .split 0 40 sharpLeaf26_97 sharpLeaf26_96
theorem sharpSub26_49_3_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 16] ![48, 16, 16, 32] sharpSub26_49_3 := by
  change (![32, 0, 0, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 16] (Function.update ![48, 16, 16, 32] (0 : I) 40) sharpLeaf26_97 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 16] (0 : I) 40) ![48, 16, 16, 32] sharpLeaf26_96
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 16, 32] : IV) (0 : I) 40 = ![40, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_97_ok
  · have eq : Function.update (![32, 0, 0, 16] : IV) (0 : I) 40 = ![40, 0, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_96_ok

def sharpSub26_49_4 : GridTree := .split 3 16 sharpLeaf26_98 sharpSub26_49_3
theorem sharpSub26_49_4_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 16, 16, 32] sharpSub26_49_4 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![48, 16, 16, 32] (3 : I) 16) sharpLeaf26_98 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 16) ![48, 16, 16, 32] sharpSub26_49_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 16, 32] : IV) (3 : I) 16 = ![48, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_98_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 16 = ![32, 0, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_49_3_ok

end MathProofs.ConcaveCoverage.Box
