import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_154 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_154_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] ![26, 36, 28, 20] sharpLeaf26_154 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] ![26, 36, 28, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_153 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_153_ok : tree19 sharpRay26 (1 : ℤ) ![26, 32, 24, 16] ![28, 36, 28, 20] sharpLeaf26_153 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 32, 24, 16] ![28, 36, 28, 20] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_41_2 : GridTree := .split 0 26 sharpLeaf26_154 sharpLeaf26_153
theorem sharpSub26_41_2_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] ![28, 36, 28, 20] sharpSub26_41_2 := by
  change (![24, 32, 24, 16] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 36, 28, 20] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] (Function.update ![28, 36, 28, 20] (0 : I) 26) sharpLeaf26_154 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 24, 16] (0 : I) 26) ![28, 36, 28, 20] sharpLeaf26_153
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 28, 20] : IV) (0 : I) 26 = ![26, 36, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_154_ok
  · have eq : Function.update (![24, 32, 24, 16] : IV) (0 : I) 26 = ![26, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_153_ok

def sharpLeaf26_152 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_152_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 20] ![28, 36, 28, 24] sharpLeaf26_152 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 24, 20] ![28, 36, 28, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_41_4 : GridTree := .split 3 20 sharpSub26_41_2 sharpLeaf26_152
theorem sharpSub26_41_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] ![28, 36, 28, 24] sharpSub26_41_4 := by
  change (![24, 32, 24, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![28, 36, 28, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] (Function.update ![28, 36, 28, 24] (3 : I) 20) sharpSub26_41_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 24, 16] (3 : I) 20) ![28, 36, 28, 24] sharpLeaf26_152
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 28, 24] : IV) (3 : I) 20 = ![28, 36, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_41_2_ok
  · have eq : Function.update (![24, 32, 24, 16] : IV) (3 : I) 20 = ![24, 32, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_152_ok

def sharpLeaf26_151 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_151_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 28, 16] ![28, 36, 32, 24] sharpLeaf26_151 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 28, 16] ![28, 36, 32, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_41_6 : GridTree := .split 2 28 sharpSub26_41_4 sharpLeaf26_151
theorem sharpSub26_41_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] ![28, 36, 32, 24] sharpSub26_41_6 := by
  change (![24, 32, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 36, 32, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] (Function.update ![28, 36, 32, 24] (2 : I) 28) sharpSub26_41_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 24, 16] (2 : I) 28) ![28, 36, 32, 24] sharpLeaf26_151
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 32, 24] : IV) (2 : I) 28 = ![28, 36, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_41_4_ok
  · have eq : Function.update (![24, 32, 24, 16] : IV) (2 : I) 28 = ![24, 32, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_151_ok

def sharpLeaf26_150 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_150_ok : tree19 sharpRay26 (1 : ℤ) ![24, 36, 24, 16] ![28, 40, 32, 24] sharpLeaf26_150 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 36, 24, 16] ![28, 40, 32, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_41_8 : GridTree := .split 1 36 sharpSub26_41_6 sharpLeaf26_150
theorem sharpSub26_41_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] ![28, 40, 32, 24] sharpSub26_41_8 := by
  change (![24, 32, 24, 16] : IV) (1 : I) ≤ 36 ∧ 36 ≤ (![28, 40, 32, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] (Function.update ![28, 40, 32, 24] (1 : I) 36) sharpSub26_41_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 24, 16] (1 : I) 36) ![28, 40, 32, 24] sharpLeaf26_150
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 40, 32, 24] : IV) (1 : I) 36 = ![28, 36, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_41_6_ok
  · have eq : Function.update (![24, 32, 24, 16] : IV) (1 : I) 36 = ![24, 36, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_150_ok

def sharpLeaf26_149 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_149_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 24, 16] ![32, 40, 32, 24] sharpLeaf26_149 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 24, 16] ![32, 40, 32, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_41_10 : GridTree := .split 0 28 sharpSub26_41_8 sharpLeaf26_149
theorem sharpSub26_41_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] ![32, 40, 32, 24] sharpSub26_41_10 := by
  change (![24, 32, 24, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 32, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] (Function.update ![32, 40, 32, 24] (0 : I) 28) sharpSub26_41_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 24, 16] (0 : I) 28) ![32, 40, 32, 24] sharpLeaf26_149
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 24] : IV) (0 : I) 28 = ![28, 40, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_41_8_ok
  · have eq : Function.update (![24, 32, 24, 16] : IV) (0 : I) 28 = ![28, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_149_ok

def sharpLeaf26_148 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_148_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 24] ![32, 40, 32, 32] sharpLeaf26_148 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 24, 24] ![32, 40, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_41_12 : GridTree := .split 3 24 sharpSub26_41_10 sharpLeaf26_148
theorem sharpSub26_41_12_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] ![32, 40, 32, 32] sharpSub26_41_12 := by
  change (![24, 32, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 16] (Function.update ![32, 40, 32, 32] (3 : I) 24) sharpSub26_41_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 24, 16] (3 : I) 24) ![32, 40, 32, 32] sharpLeaf26_148
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 32] : IV) (3 : I) 24 = ![32, 40, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_41_10_ok
  · have eq : Function.update (![24, 32, 24, 16] : IV) (3 : I) 24 = ![24, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_148_ok

end MathProofs.ConcaveCoverage.Box
