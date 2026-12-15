import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_270 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_270_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 48] ![24, 32, 32, 64] sharpLeaf26_270 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 16, 48] ![24, 32, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_269 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_269_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 48] ![32, 32, 32, 64] sharpLeaf26_269 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 16, 48] ![32, 32, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_22_2 : GridTree := .split 0 24 sharpLeaf26_270 sharpLeaf26_269
theorem sharpSub26_22_2_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 48] ![32, 32, 32, 64] sharpSub26_22_2 := by
  change (![16, 16, 16, 48] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 48] (Function.update ![32, 32, 32, 64] (0 : I) 24) sharpLeaf26_270 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 48] (0 : I) 24) ![32, 32, 32, 64] sharpLeaf26_269
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (0 : I) 24 = ![24, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_270_ok
  · have eq : Function.update (![16, 16, 16, 48] : IV) (0 : I) 24 = ![24, 16, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_269_ok

end MathProofs.ConcaveCoverage.Box
