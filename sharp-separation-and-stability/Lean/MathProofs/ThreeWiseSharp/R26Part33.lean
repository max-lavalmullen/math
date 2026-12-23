import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_210 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_210_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] ![24, 8, 48, 48] sharpLeaf26_210 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] ![24, 8, 48, 48] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_209 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_209_ok : tree19 sharpRay26 (1 : ℤ) ![16, 8, 32, 32] ![24, 16, 40, 48] sharpLeaf26_209 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 8, 32, 32] ![24, 16, 40, 48] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_208 : GridTree := .leaf (some (12 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_208_ok : tree19 sharpRay26 (1 : ℤ) ![16, 8, 40, 32] ![24, 16, 48, 48] sharpLeaf26_208 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 8, 40, 32] ![24, 16, 48, 48] (some (12 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_33_3 : GridTree := .split 2 40 sharpLeaf26_209 sharpLeaf26_208
theorem sharpSub26_33_3_ok : tree19 sharpRay26 (1 : ℤ) ![16, 8, 32, 32] ![24, 16, 48, 48] sharpSub26_33_3 := by
  change (![16, 8, 32, 32] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 16, 48, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 8, 32, 32] (Function.update ![24, 16, 48, 48] (2 : I) 40) sharpLeaf26_209 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 8, 32, 32] (2 : I) 40) ![24, 16, 48, 48] sharpLeaf26_208
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 16, 48, 48] : IV) (2 : I) 40 = ![24, 16, 40, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_209_ok
  · have eq : Function.update (![16, 8, 32, 32] : IV) (2 : I) 40 = ![16, 8, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_208_ok

def sharpSub26_33_4 : GridTree := .split 1 8 sharpLeaf26_210 sharpSub26_33_3
theorem sharpSub26_33_4_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] ![24, 16, 48, 48] sharpSub26_33_4 := by
  change (![16, 0, 32, 32] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![24, 16, 48, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![24, 16, 48, 48] (1 : I) 8) sharpLeaf26_210 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (1 : I) 8) ![24, 16, 48, 48] sharpSub26_33_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 16, 48, 48] : IV) (1 : I) 8 = ![24, 8, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_210_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (1 : I) 8 = ![16, 8, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_33_3_ok

def sharpLeaf26_207 : GridTree := .leaf (some (12 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_207_ok : tree19 sharpRay26 (1 : ℤ) ![24, 0, 32, 32] ![32, 8, 40, 48] sharpLeaf26_207 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 0, 32, 32] ![32, 8, 40, 48] (some (12 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_206 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_206_ok : tree19 sharpRay26 (1 : ℤ) ![24, 0, 40, 32] ![32, 8, 48, 48] sharpLeaf26_206 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 0, 40, 32] ![32, 8, 48, 48] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_33_7 : GridTree := .split 2 40 sharpLeaf26_207 sharpLeaf26_206
theorem sharpSub26_33_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 0, 32, 32] ![32, 8, 48, 48] sharpSub26_33_7 := by
  change (![24, 0, 32, 32] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 8, 48, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 0, 32, 32] (Function.update ![32, 8, 48, 48] (2 : I) 40) sharpLeaf26_207 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 0, 32, 32] (2 : I) 40) ![32, 8, 48, 48] sharpLeaf26_206
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 8, 48, 48] : IV) (2 : I) 40 = ![32, 8, 40, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_207_ok
  · have eq : Function.update (![24, 0, 32, 32] : IV) (2 : I) 40 = ![24, 0, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_206_ok

def sharpLeaf26_205 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_205_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 32] ![32, 16, 48, 48] sharpLeaf26_205 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 8, 32, 32] ![32, 16, 48, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_33_9 : GridTree := .split 1 8 sharpSub26_33_7 sharpLeaf26_205
theorem sharpSub26_33_9_ok : tree19 sharpRay26 (1 : ℤ) ![24, 0, 32, 32] ![32, 16, 48, 48] sharpSub26_33_9 := by
  change (![24, 0, 32, 32] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![32, 16, 48, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 0, 32, 32] (Function.update ![32, 16, 48, 48] (1 : I) 8) sharpSub26_33_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 0, 32, 32] (1 : I) 8) ![32, 16, 48, 48] sharpLeaf26_205
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 48] : IV) (1 : I) 8 = ![32, 8, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_33_7_ok
  · have eq : Function.update (![24, 0, 32, 32] : IV) (1 : I) 8 = ![24, 8, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_205_ok

def sharpSub26_33_10 : GridTree := .split 0 24 sharpSub26_33_4 sharpSub26_33_9
theorem sharpSub26_33_10_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] ![32, 16, 48, 48] sharpSub26_33_10 := by
  change (![16, 0, 32, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 48, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 16, 48, 48] (0 : I) 24) sharpSub26_33_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (0 : I) 24) ![32, 16, 48, 48] sharpSub26_33_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 48] : IV) (0 : I) 24 = ![24, 16, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_33_4_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (0 : I) 24 = ![24, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_33_9_ok

def sharpLeaf26_204 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_204_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 48] ![32, 16, 48, 64] sharpLeaf26_204 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 32, 48] ![32, 16, 48, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_33_12 : GridTree := .split 3 48 sharpSub26_33_10 sharpLeaf26_204
theorem sharpSub26_33_12_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] ![32, 16, 48, 64] sharpSub26_33_12 := by
  change (![16, 0, 32, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 48, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 16, 48, 64] (3 : I) 48) sharpSub26_33_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (3 : I) 48) ![32, 16, 48, 64] sharpLeaf26_204
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 64] : IV) (3 : I) 48 = ![32, 16, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_33_10_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (3 : I) 48 = ![16, 0, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_204_ok

def sharpLeaf26_203 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_203_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 48, 32] ![32, 16, 64, 64] sharpLeaf26_203 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 48, 32] ![32, 16, 64, 64] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_33_14 : GridTree := .split 2 48 sharpSub26_33_12 sharpLeaf26_203
theorem sharpSub26_33_14_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] ![32, 16, 64, 64] sharpSub26_33_14 := by
  change (![16, 0, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 16, 64, 64] (2 : I) 48) sharpSub26_33_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (2 : I) 48) ![32, 16, 64, 64] sharpLeaf26_203
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 64, 64] : IV) (2 : I) 48 = ![32, 16, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_33_12_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (2 : I) 48 = ![16, 0, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_203_ok

end MathProofs.ConcaveCoverage.Box
