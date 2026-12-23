import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_122 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_122_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] ![16, 48, 48, 32] sharpLeaf26_122 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] ![16, 48, 48, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_121 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_121_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 48, 0] ![16, 48, 64, 32] sharpLeaf26_121 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 48, 0] ![16, 48, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_46_2 : GridTree := .split 2 48 sharpLeaf26_122 sharpLeaf26_121
theorem sharpSub26_46_2_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] ![16, 48, 64, 32] sharpSub26_46_2 := by
  change (![0, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![16, 48, 64, 32] (2 : I) 48) sharpLeaf26_122 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 0] (2 : I) 48) ![16, 48, 64, 32] sharpLeaf26_121
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 64, 32] : IV) (2 : I) 48 = ![16, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_122_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (2 : I) 48 = ![0, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_121_ok

def sharpLeaf26_120 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_120_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 32, 0] ![16, 64, 48, 32] sharpLeaf26_120 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 48, 32, 0] ![16, 64, 48, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_119 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_119_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 48, 0] ![16, 64, 64, 32] sharpLeaf26_119 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 48, 48, 0] ![16, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_46_5 : GridTree := .split 2 48 sharpLeaf26_120 sharpLeaf26_119
theorem sharpSub26_46_5_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 32, 0] ![16, 64, 64, 32] sharpSub26_46_5 := by
  change (![0, 48, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 48, 32, 0] (Function.update ![16, 64, 64, 32] (2 : I) 48) sharpLeaf26_120 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 48, 32, 0] (2 : I) 48) ![16, 64, 64, 32] sharpLeaf26_119
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 64, 32] : IV) (2 : I) 48 = ![16, 64, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_120_ok
  · have eq : Function.update (![0, 48, 32, 0] : IV) (2 : I) 48 = ![0, 48, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_119_ok

def sharpSub26_46_6 : GridTree := .split 1 48 sharpSub26_46_2 sharpSub26_46_5
theorem sharpSub26_46_6_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] sharpSub26_46_6 := by
  change (![0, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![16, 64, 64, 32] (1 : I) 48) sharpSub26_46_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 0] (1 : I) 48) ![16, 64, 64, 32] sharpSub26_46_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 64, 32] : IV) (1 : I) 48 = ![16, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_46_2_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (1 : I) 48 = ![0, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_46_5_ok

end MathProofs.ConcaveCoverage.Box
