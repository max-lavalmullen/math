import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_226 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_226_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![26, 28, 36, 20] sharpLeaf26_226 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![26, 28, 36, 20] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_225 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_225_ok : tree19 sharpRay26 (1 : ℤ) ![26, 24, 32, 16] ![28, 28, 36, 20] sharpLeaf26_225 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 24, 32, 16] ![28, 28, 36, 20] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_30_2 : GridTree := .split 0 26 sharpLeaf26_226 sharpLeaf26_225
theorem sharpSub26_30_2_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![28, 28, 36, 20] sharpSub26_30_2 := by
  change (![24, 24, 32, 16] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 28, 36, 20] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] (Function.update ![28, 28, 36, 20] (0 : I) 26) sharpLeaf26_226 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 16] (0 : I) 26) ![28, 28, 36, 20] sharpLeaf26_225
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 36, 20] : IV) (0 : I) 26 = ![26, 28, 36, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_226_ok
  · have eq : Function.update (![24, 24, 32, 16] : IV) (0 : I) 26 = ![26, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_225_ok

def sharpLeaf26_224 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_224_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 20] ![28, 28, 36, 24] sharpLeaf26_224 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 32, 20] ![28, 28, 36, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_30_4 : GridTree := .split 3 20 sharpSub26_30_2 sharpLeaf26_224
theorem sharpSub26_30_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![28, 28, 36, 24] sharpSub26_30_4 := by
  change (![24, 24, 32, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![28, 28, 36, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] (Function.update ![28, 28, 36, 24] (3 : I) 20) sharpSub26_30_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 16] (3 : I) 20) ![28, 28, 36, 24] sharpLeaf26_224
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 36, 24] : IV) (3 : I) 20 = ![28, 28, 36, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_30_2_ok
  · have eq : Function.update (![24, 24, 32, 16] : IV) (3 : I) 20 = ![24, 24, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_224_ok

def sharpLeaf26_223 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_223_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 36, 16] ![28, 28, 40, 24] sharpLeaf26_223 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 36, 16] ![28, 28, 40, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_30_6 : GridTree := .split 2 36 sharpSub26_30_4 sharpLeaf26_223
theorem sharpSub26_30_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![28, 28, 40, 24] sharpSub26_30_6 := by
  change (![24, 24, 32, 16] : IV) (2 : I) ≤ 36 ∧ 36 ≤ (![28, 28, 40, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] (Function.update ![28, 28, 40, 24] (2 : I) 36) sharpSub26_30_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 16] (2 : I) 36) ![28, 28, 40, 24] sharpLeaf26_223
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 40, 24] : IV) (2 : I) 36 = ![28, 28, 36, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_30_4_ok
  · have eq : Function.update (![24, 24, 32, 16] : IV) (2 : I) 36 = ![24, 24, 36, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_223_ok

def sharpLeaf26_222 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_222_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 32, 16] ![28, 32, 40, 24] sharpLeaf26_222 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 32, 16] ![28, 32, 40, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_30_8 : GridTree := .split 1 28 sharpSub26_30_6 sharpLeaf26_222
theorem sharpSub26_30_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![28, 32, 40, 24] sharpSub26_30_8 := by
  change (![24, 24, 32, 16] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 40, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] (Function.update ![28, 32, 40, 24] (1 : I) 28) sharpSub26_30_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 16] (1 : I) 28) ![28, 32, 40, 24] sharpLeaf26_222
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 40, 24] : IV) (1 : I) 28 = ![28, 28, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_30_6_ok
  · have eq : Function.update (![24, 24, 32, 16] : IV) (1 : I) 28 = ![24, 28, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_222_ok

def sharpLeaf26_221 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_221_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 32, 16] ![32, 32, 40, 24] sharpLeaf26_221 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 32, 16] ![32, 32, 40, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_30_10 : GridTree := .split 0 28 sharpSub26_30_8 sharpLeaf26_221
theorem sharpSub26_30_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![32, 32, 40, 24] sharpSub26_30_10 := by
  change (![24, 24, 32, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 40, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] (Function.update ![32, 32, 40, 24] (0 : I) 28) sharpSub26_30_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 16] (0 : I) 28) ![32, 32, 40, 24] sharpLeaf26_221
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 40, 24] : IV) (0 : I) 28 = ![28, 32, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_30_8_ok
  · have eq : Function.update (![24, 24, 32, 16] : IV) (0 : I) 28 = ![28, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_221_ok

def sharpLeaf26_220 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_220_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 24] ![32, 32, 40, 32] sharpLeaf26_220 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 32, 24] ![32, 32, 40, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_30_12 : GridTree := .split 3 24 sharpSub26_30_10 sharpLeaf26_220
theorem sharpSub26_30_12_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![32, 32, 40, 32] sharpSub26_30_12 := by
  change (![24, 24, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 40, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] (Function.update ![32, 32, 40, 32] (3 : I) 24) sharpSub26_30_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 16] (3 : I) 24) ![32, 32, 40, 32] sharpLeaf26_220
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 40, 32] : IV) (3 : I) 24 = ![32, 32, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_30_10_ok
  · have eq : Function.update (![24, 24, 32, 16] : IV) (3 : I) 24 = ![24, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_220_ok

def sharpLeaf26_219 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_219_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 40, 16] ![32, 32, 48, 32] sharpLeaf26_219 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 40, 16] ![32, 32, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_30_14 : GridTree := .split 2 40 sharpSub26_30_12 sharpLeaf26_219
theorem sharpSub26_30_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] ![32, 32, 48, 32] sharpSub26_30_14 := by
  change (![24, 24, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 32, 48, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 16] (Function.update ![32, 32, 48, 32] (2 : I) 40) sharpSub26_30_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 16] (2 : I) 40) ![32, 32, 48, 32] sharpLeaf26_219
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 32] : IV) (2 : I) 40 = ![32, 32, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_30_12_ok
  · have eq : Function.update (![24, 24, 32, 16] : IV) (2 : I) 40 = ![24, 24, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_219_ok

end MathProofs.ConcaveCoverage.Box
