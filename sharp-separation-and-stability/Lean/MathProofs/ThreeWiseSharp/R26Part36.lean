import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_193 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_193_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 48, 16, 16] sharpLeaf26_193 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 48, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_192 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_192_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 16] ![24, 48, 16, 32] sharpLeaf26_192 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 0, 16] ![24, 48, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_191 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_191_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 16] ![32, 40, 8, 32] sharpLeaf26_191 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 0, 16] ![32, 40, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_190 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_190_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 16] ![28, 40, 16, 24] sharpLeaf26_190 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 8, 16] ![28, 40, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_189 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_189_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 8, 16] ![32, 40, 16, 24] sharpLeaf26_189 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 8, 16] ![32, 40, 16, 24] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_36_5 : GridTree := .split 0 28 sharpLeaf26_190 sharpLeaf26_189
theorem sharpSub26_36_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 16] ![32, 40, 16, 24] sharpSub26_36_5 := by
  change (![24, 32, 8, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 16, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 16] (Function.update ![32, 40, 16, 24] (0 : I) 28) sharpLeaf26_190 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 8, 16] (0 : I) 28) ![32, 40, 16, 24] sharpLeaf26_189
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 24] : IV) (0 : I) 28 = ![28, 40, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_190_ok
  · have eq : Function.update (![24, 32, 8, 16] : IV) (0 : I) 28 = ![28, 32, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_189_ok

def sharpLeaf26_188 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_188_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 24] ![28, 40, 16, 32] sharpLeaf26_188 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 8, 24] ![28, 40, 16, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_187 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_187_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 8, 24] ![32, 40, 16, 32] sharpLeaf26_187 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 8, 24] ![32, 40, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_36_8 : GridTree := .split 0 28 sharpLeaf26_188 sharpLeaf26_187
theorem sharpSub26_36_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 24] ![32, 40, 16, 32] sharpSub26_36_8 := by
  change (![24, 32, 8, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 24] (Function.update ![32, 40, 16, 32] (0 : I) 28) sharpLeaf26_188 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 8, 24] (0 : I) 28) ![32, 40, 16, 32] sharpLeaf26_187
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 32] : IV) (0 : I) 28 = ![28, 40, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_188_ok
  · have eq : Function.update (![24, 32, 8, 24] : IV) (0 : I) 28 = ![28, 32, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_187_ok

def sharpSub26_36_9 : GridTree := .split 3 24 sharpSub26_36_5 sharpSub26_36_8
theorem sharpSub26_36_9_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 16] ![32, 40, 16, 32] sharpSub26_36_9 := by
  change (![24, 32, 8, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 16] (Function.update ![32, 40, 16, 32] (3 : I) 24) sharpSub26_36_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 8, 16] (3 : I) 24) ![32, 40, 16, 32] sharpSub26_36_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 32] : IV) (3 : I) 24 = ![32, 40, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_36_5_ok
  · have eq : Function.update (![24, 32, 8, 16] : IV) (3 : I) 24 = ![24, 32, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_36_8_ok

def sharpSub26_36_10 : GridTree := .split 2 8 sharpLeaf26_191 sharpSub26_36_9
theorem sharpSub26_36_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 16] ![32, 40, 16, 32] sharpSub26_36_10 := by
  change (![24, 32, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 16, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 16] (Function.update ![32, 40, 16, 32] (2 : I) 8) sharpLeaf26_191 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 0, 16] (2 : I) 8) ![32, 40, 16, 32] sharpSub26_36_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 32] : IV) (2 : I) 8 = ![32, 40, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_191_ok
  · have eq : Function.update (![24, 32, 0, 16] : IV) (2 : I) 8 = ![24, 32, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_36_9_ok

def sharpLeaf26_186 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_186_ok : tree19 sharpRay26 (1 : ℤ) ![24, 40, 0, 16] ![32, 48, 16, 32] sharpLeaf26_186 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 40, 0, 16] ![32, 48, 16, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_36_12 : GridTree := .split 1 40 sharpSub26_36_10 sharpLeaf26_186
theorem sharpSub26_36_12_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 16] ![32, 48, 16, 32] sharpSub26_36_12 := by
  change (![24, 32, 0, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 16, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 16] (Function.update ![32, 48, 16, 32] (1 : I) 40) sharpSub26_36_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 0, 16] (1 : I) 40) ![32, 48, 16, 32] sharpLeaf26_186
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 32] : IV) (1 : I) 40 = ![32, 40, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_36_10_ok
  · have eq : Function.update (![24, 32, 0, 16] : IV) (1 : I) 40 = ![24, 40, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_186_ok

def sharpSub26_36_13 : GridTree := .split 0 24 sharpLeaf26_192 sharpSub26_36_12
theorem sharpSub26_36_13_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 16] ![32, 48, 16, 32] sharpSub26_36_13 := by
  change (![16, 32, 0, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 16] (Function.update ![32, 48, 16, 32] (0 : I) 24) sharpLeaf26_192 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 16] (0 : I) 24) ![32, 48, 16, 32] sharpSub26_36_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 32] : IV) (0 : I) 24 = ![24, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_192_ok
  · have eq : Function.update (![16, 32, 0, 16] : IV) (0 : I) 24 = ![24, 32, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_36_12_ok

def sharpSub26_36_14 : GridTree := .split 3 16 sharpLeaf26_193 sharpSub26_36_13
theorem sharpSub26_36_14_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 48, 16, 32] sharpSub26_36_14 := by
  change (![16, 32, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 0] (Function.update ![32, 48, 16, 32] (3 : I) 16) sharpLeaf26_193 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 0] (3 : I) 16) ![32, 48, 16, 32] sharpSub26_36_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 32] : IV) (3 : I) 16 = ![32, 48, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_193_ok
  · have eq : Function.update (![16, 32, 0, 0] : IV) (3 : I) 16 = ![16, 32, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_36_13_ok

end MathProofs.ConcaveCoverage.Box
