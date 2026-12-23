import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_218 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_218_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 48, 0] ![32, 32, 64, 16] sharpLeaf26_218 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 48, 0] ![32, 32, 64, 16] (some (0 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpLeaf26_217 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_217_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 48, 16] ![24, 32, 64, 32] sharpLeaf26_217 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 48, 16] ![24, 32, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpLeaf26_216 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_216_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 48, 16] ![32, 32, 64, 32] sharpLeaf26_216 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 48, 16] ![32, 32, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_31_3 : GridTree := .split 0 24 sharpLeaf26_217 sharpLeaf26_216
theorem sharpSub26_31_3_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 48, 16] ![32, 32, 64, 32] sharpSub26_31_3 := by
  change (![16, 16, 48, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 48, 16] (Function.update ![32, 32, 64, 32] (0 : I) 24) sharpLeaf26_217 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 48, 16] (0 : I) 24) ![32, 32, 64, 32] sharpLeaf26_216
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (0 : I) 24 = ![24, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_217_ok
  · have eq : Function.update (![16, 16, 48, 16] : IV) (0 : I) 24 = ![24, 16, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_216_ok

def sharpSub26_31_4 : GridTree := .split 3 16 sharpLeaf26_218 sharpSub26_31_3
theorem sharpSub26_31_4_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 48, 0] ![32, 32, 64, 32] sharpSub26_31_4 := by
  change (![16, 16, 48, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 48, 0] (Function.update ![32, 32, 64, 32] (3 : I) 16) sharpLeaf26_218 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 48, 0] (3 : I) 16) ![32, 32, 64, 32] sharpSub26_31_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (3 : I) 16 = ![32, 32, 64, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_218_ok
  · have eq : Function.update (![16, 16, 48, 0] : IV) (3 : I) 16 = ![16, 16, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_31_3_ok

end MathProofs.ConcaveCoverage.Box
