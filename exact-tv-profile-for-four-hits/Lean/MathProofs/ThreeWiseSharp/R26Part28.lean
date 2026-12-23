import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_233 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_233_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] ![26, 20, 36, 28] sharpLeaf26_233 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] ![26, 20, 36, 28] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_232 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_232_ok : tree19 sharpRay26 (1 : ℤ) ![26, 16, 32, 24] ![28, 20, 36, 28] sharpLeaf26_232 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 16, 32, 24] ![28, 20, 36, 28] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_28_2 : GridTree := .split 0 26 sharpLeaf26_233 sharpLeaf26_232
theorem sharpSub26_28_2_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] ![28, 20, 36, 28] sharpSub26_28_2 := by
  change (![24, 16, 32, 24] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 20, 36, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] (Function.update ![28, 20, 36, 28] (0 : I) 26) sharpLeaf26_233 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 24] (0 : I) 26) ![28, 20, 36, 28] sharpLeaf26_232
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 36, 28] : IV) (0 : I) 26 = ![26, 20, 36, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_233_ok
  · have eq : Function.update (![24, 16, 32, 24] : IV) (0 : I) 26 = ![26, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_232_ok

def sharpLeaf26_231 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_231_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 28] ![28, 20, 36, 32] sharpLeaf26_231 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 32, 28] ![28, 20, 36, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_28_4 : GridTree := .split 3 28 sharpSub26_28_2 sharpLeaf26_231
theorem sharpSub26_28_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] ![28, 20, 36, 32] sharpSub26_28_4 := by
  change (![24, 16, 32, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 20, 36, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] (Function.update ![28, 20, 36, 32] (3 : I) 28) sharpSub26_28_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 24] (3 : I) 28) ![28, 20, 36, 32] sharpLeaf26_231
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 36, 32] : IV) (3 : I) 28 = ![28, 20, 36, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_28_2_ok
  · have eq : Function.update (![24, 16, 32, 24] : IV) (3 : I) 28 = ![24, 16, 32, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_231_ok

def sharpLeaf26_230 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_230_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 36, 24] ![28, 20, 40, 32] sharpLeaf26_230 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 36, 24] ![28, 20, 40, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_28_6 : GridTree := .split 2 36 sharpSub26_28_4 sharpLeaf26_230
theorem sharpSub26_28_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] ![28, 20, 40, 32] sharpSub26_28_6 := by
  change (![24, 16, 32, 24] : IV) (2 : I) ≤ 36 ∧ 36 ≤ (![28, 20, 40, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] (Function.update ![28, 20, 40, 32] (2 : I) 36) sharpSub26_28_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 24] (2 : I) 36) ![28, 20, 40, 32] sharpLeaf26_230
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 40, 32] : IV) (2 : I) 36 = ![28, 20, 36, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_28_4_ok
  · have eq : Function.update (![24, 16, 32, 24] : IV) (2 : I) 36 = ![24, 16, 36, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_230_ok

def sharpLeaf26_229 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_229_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 24] ![28, 24, 40, 32] sharpLeaf26_229 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 32, 24] ![28, 24, 40, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_28_8 : GridTree := .split 1 20 sharpSub26_28_6 sharpLeaf26_229
theorem sharpSub26_28_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] ![28, 24, 40, 32] sharpSub26_28_8 := by
  change (![24, 16, 32, 24] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 40, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] (Function.update ![28, 24, 40, 32] (1 : I) 20) sharpSub26_28_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 24] (1 : I) 20) ![28, 24, 40, 32] sharpLeaf26_229
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 40, 32] : IV) (1 : I) 20 = ![28, 20, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_28_6_ok
  · have eq : Function.update (![24, 16, 32, 24] : IV) (1 : I) 20 = ![24, 20, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_229_ok

def sharpLeaf26_228 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_228_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 24] ![32, 24, 40, 32] sharpLeaf26_228 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 32, 24] ![32, 24, 40, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_28_10 : GridTree := .split 0 28 sharpSub26_28_8 sharpLeaf26_228
theorem sharpSub26_28_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] ![32, 24, 40, 32] sharpSub26_28_10 := by
  change (![24, 16, 32, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 40, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 24] (Function.update ![32, 24, 40, 32] (0 : I) 28) sharpSub26_28_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 24] (0 : I) 28) ![32, 24, 40, 32] sharpLeaf26_228
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 40, 32] : IV) (0 : I) 28 = ![28, 24, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_28_8_ok
  · have eq : Function.update (![24, 16, 32, 24] : IV) (0 : I) 28 = ![28, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_228_ok

end MathProofs.ConcaveCoverage.Box
