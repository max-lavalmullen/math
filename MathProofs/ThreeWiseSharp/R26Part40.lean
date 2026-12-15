import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_160 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_160_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] ![26, 36, 20, 28] sharpLeaf26_160 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] ![26, 36, 20, 28] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_159 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_159_ok : tree19 sharpRay26 (1 : ℤ) ![26, 32, 16, 24] ![28, 36, 20, 28] sharpLeaf26_159 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 32, 16, 24] ![28, 36, 20, 28] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_40_2 : GridTree := .split 0 26 sharpLeaf26_160 sharpLeaf26_159
theorem sharpSub26_40_2_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] ![28, 36, 20, 28] sharpSub26_40_2 := by
  change (![24, 32, 16, 24] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 36, 20, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] (Function.update ![28, 36, 20, 28] (0 : I) 26) sharpLeaf26_160 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 24] (0 : I) 26) ![28, 36, 20, 28] sharpLeaf26_159
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 20, 28] : IV) (0 : I) 26 = ![26, 36, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_160_ok
  · have eq : Function.update (![24, 32, 16, 24] : IV) (0 : I) 26 = ![26, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_159_ok

def sharpLeaf26_158 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_158_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 28] ![28, 36, 20, 32] sharpLeaf26_158 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 16, 28] ![28, 36, 20, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_40_4 : GridTree := .split 3 28 sharpSub26_40_2 sharpLeaf26_158
theorem sharpSub26_40_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] ![28, 36, 20, 32] sharpSub26_40_4 := by
  change (![24, 32, 16, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 36, 20, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] (Function.update ![28, 36, 20, 32] (3 : I) 28) sharpSub26_40_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 24] (3 : I) 28) ![28, 36, 20, 32] sharpLeaf26_158
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 20, 32] : IV) (3 : I) 28 = ![28, 36, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_40_2_ok
  · have eq : Function.update (![24, 32, 16, 24] : IV) (3 : I) 28 = ![24, 32, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_158_ok

def sharpLeaf26_157 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_157_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 20, 24] ![28, 36, 24, 32] sharpLeaf26_157 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 20, 24] ![28, 36, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_40_6 : GridTree := .split 2 20 sharpSub26_40_4 sharpLeaf26_157
theorem sharpSub26_40_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] ![28, 36, 24, 32] sharpSub26_40_6 := by
  change (![24, 32, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 36, 24, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] (Function.update ![28, 36, 24, 32] (2 : I) 20) sharpSub26_40_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 24] (2 : I) 20) ![28, 36, 24, 32] sharpLeaf26_157
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 24, 32] : IV) (2 : I) 20 = ![28, 36, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_40_4_ok
  · have eq : Function.update (![24, 32, 16, 24] : IV) (2 : I) 20 = ![24, 32, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_157_ok

def sharpLeaf26_156 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_156_ok : tree19 sharpRay26 (1 : ℤ) ![24, 36, 16, 24] ![28, 40, 24, 32] sharpLeaf26_156 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 36, 16, 24] ![28, 40, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_40_8 : GridTree := .split 1 36 sharpSub26_40_6 sharpLeaf26_156
theorem sharpSub26_40_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] ![28, 40, 24, 32] sharpSub26_40_8 := by
  change (![24, 32, 16, 24] : IV) (1 : I) ≤ 36 ∧ 36 ≤ (![28, 40, 24, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] (Function.update ![28, 40, 24, 32] (1 : I) 36) sharpSub26_40_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 24] (1 : I) 36) ![28, 40, 24, 32] sharpLeaf26_156
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 40, 24, 32] : IV) (1 : I) 36 = ![28, 36, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_40_6_ok
  · have eq : Function.update (![24, 32, 16, 24] : IV) (1 : I) 36 = ![24, 36, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_156_ok

def sharpLeaf26_155 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_155_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 24] ![32, 40, 24, 32] sharpLeaf26_155 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 16, 24] ![32, 40, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_40_10 : GridTree := .split 0 28 sharpSub26_40_8 sharpLeaf26_155
theorem sharpSub26_40_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] ![32, 40, 24, 32] sharpSub26_40_10 := by
  change (![24, 32, 16, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 24, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 24] (Function.update ![32, 40, 24, 32] (0 : I) 28) sharpSub26_40_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 24] (0 : I) 28) ![32, 40, 24, 32] sharpLeaf26_155
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 24, 32] : IV) (0 : I) 28 = ![28, 40, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_40_8_ok
  · have eq : Function.update (![24, 32, 16, 24] : IV) (0 : I) 28 = ![28, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_155_ok

end MathProofs.ConcaveCoverage.Box
