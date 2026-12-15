import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_146 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_146_ok : tree19 sharpRay26 (1 : ℤ) ![16, 48, 0, 0] ![32, 64, 16, 32] sharpLeaf26_146 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 48, 0, 0] ![32, 64, 16, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_145 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_145_ok : tree19 sharpRay26 (1 : ℤ) ![16, 48, 16, 0] ![32, 64, 32, 16] sharpLeaf26_145 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 48, 16, 0] ![32, 64, 32, 16] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_144 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_144_ok : tree19 sharpRay26 (1 : ℤ) ![16, 48, 16, 16] ![24, 64, 32, 32] sharpLeaf26_144 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 48, 16, 16] ![24, 64, 32, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_143 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_143_ok : tree19 sharpRay26 (1 : ℤ) ![24, 48, 16, 16] ![32, 64, 32, 32] sharpLeaf26_143 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 48, 16, 16] ![32, 64, 32, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_43_4 : GridTree := .split 0 24 sharpLeaf26_144 sharpLeaf26_143
theorem sharpSub26_43_4_ok : tree19 sharpRay26 (1 : ℤ) ![16, 48, 16, 16] ![32, 64, 32, 32] sharpSub26_43_4 := by
  change (![16, 48, 16, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 64, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 48, 16, 16] (Function.update ![32, 64, 32, 32] (0 : I) 24) sharpLeaf26_144 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 48, 16, 16] (0 : I) 24) ![32, 64, 32, 32] sharpLeaf26_143
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 32] : IV) (0 : I) 24 = ![24, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_144_ok
  · have eq : Function.update (![16, 48, 16, 16] : IV) (0 : I) 24 = ![24, 48, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_143_ok

def sharpSub26_43_5 : GridTree := .split 3 16 sharpLeaf26_145 sharpSub26_43_4
theorem sharpSub26_43_5_ok : tree19 sharpRay26 (1 : ℤ) ![16, 48, 16, 0] ![32, 64, 32, 32] sharpSub26_43_5 := by
  change (![16, 48, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 48, 16, 0] (Function.update ![32, 64, 32, 32] (3 : I) 16) sharpLeaf26_145 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 48, 16, 0] (3 : I) 16) ![32, 64, 32, 32] sharpSub26_43_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 32] : IV) (3 : I) 16 = ![32, 64, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_145_ok
  · have eq : Function.update (![16, 48, 16, 0] : IV) (3 : I) 16 = ![16, 48, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_43_4_ok

def sharpSub26_43_6 : GridTree := .split 2 16 sharpLeaf26_146 sharpSub26_43_5
theorem sharpSub26_43_6_ok : tree19 sharpRay26 (1 : ℤ) ![16, 48, 0, 0] ![32, 64, 32, 32] sharpSub26_43_6 := by
  change (![16, 48, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 48, 0, 0] (Function.update ![32, 64, 32, 32] (2 : I) 16) sharpLeaf26_146 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 48, 0, 0] (2 : I) 16) ![32, 64, 32, 32] sharpSub26_43_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 32] : IV) (2 : I) 16 = ![32, 64, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_146_ok
  · have eq : Function.update (![16, 48, 0, 0] : IV) (2 : I) 16 = ![16, 48, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_43_5_ok

end MathProofs.ConcaveCoverage.Box
