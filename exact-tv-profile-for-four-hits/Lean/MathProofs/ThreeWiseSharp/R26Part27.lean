import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_242 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_242_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] ![28, 20, 40, 24] sharpLeaf26_242 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] ![28, 20, 40, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_241 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_241_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 16] ![28, 24, 36, 20] sharpLeaf26_241 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 32, 16] ![28, 24, 36, 20] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_240 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_240_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 20] ![26, 24, 36, 24] sharpLeaf26_240 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 32, 20] ![26, 24, 36, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_239 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_239_ok : tree19 sharpRay26 (1 : ℤ) ![26, 20, 32, 20] ![28, 24, 36, 24] sharpLeaf26_239 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 20, 32, 20] ![28, 24, 36, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_27_4 : GridTree := .split 0 26 sharpLeaf26_240 sharpLeaf26_239
theorem sharpSub26_27_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 20] ![28, 24, 36, 24] sharpSub26_27_4 := by
  change (![24, 20, 32, 20] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 24, 36, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 20] (Function.update ![28, 24, 36, 24] (0 : I) 26) sharpLeaf26_240 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 32, 20] (0 : I) 26) ![28, 24, 36, 24] sharpLeaf26_239
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 36, 24] : IV) (0 : I) 26 = ![26, 24, 36, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_240_ok
  · have eq : Function.update (![24, 20, 32, 20] : IV) (0 : I) 26 = ![26, 20, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_239_ok

def sharpSub26_27_5 : GridTree := .split 3 20 sharpLeaf26_241 sharpSub26_27_4
theorem sharpSub26_27_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 16] ![28, 24, 36, 24] sharpSub26_27_5 := by
  change (![24, 20, 32, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 36, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 16] (Function.update ![28, 24, 36, 24] (3 : I) 20) sharpLeaf26_241 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 32, 16] (3 : I) 20) ![28, 24, 36, 24] sharpSub26_27_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 36, 24] : IV) (3 : I) 20 = ![28, 24, 36, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_241_ok
  · have eq : Function.update (![24, 20, 32, 16] : IV) (3 : I) 20 = ![24, 20, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_27_4_ok

def sharpLeaf26_238 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_238_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 36, 16] ![28, 24, 40, 24] sharpLeaf26_238 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 36, 16] ![28, 24, 40, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_27_7 : GridTree := .split 2 36 sharpSub26_27_5 sharpLeaf26_238
theorem sharpSub26_27_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 16] ![28, 24, 40, 24] sharpSub26_27_7 := by
  change (![24, 20, 32, 16] : IV) (2 : I) ≤ 36 ∧ 36 ≤ (![28, 24, 40, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 32, 16] (Function.update ![28, 24, 40, 24] (2 : I) 36) sharpSub26_27_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 32, 16] (2 : I) 36) ![28, 24, 40, 24] sharpLeaf26_238
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 40, 24] : IV) (2 : I) 36 = ![28, 24, 36, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_27_5_ok
  · have eq : Function.update (![24, 20, 32, 16] : IV) (2 : I) 36 = ![24, 20, 36, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_238_ok

def sharpSub26_27_8 : GridTree := .split 1 20 sharpLeaf26_242 sharpSub26_27_7
theorem sharpSub26_27_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] ![28, 24, 40, 24] sharpSub26_27_8 := by
  change (![24, 16, 32, 16] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 40, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![28, 24, 40, 24] (1 : I) 20) sharpLeaf26_242 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (1 : I) 20) ![28, 24, 40, 24] sharpSub26_27_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 40, 24] : IV) (1 : I) 20 = ![28, 20, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_242_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (1 : I) 20 = ![24, 20, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_27_7_ok

def sharpLeaf26_237 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_237_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 16] ![32, 20, 36, 20] sharpLeaf26_237 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 32, 16] ![32, 20, 36, 20] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_236 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_236_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 20] ![32, 20, 36, 24] sharpLeaf26_236 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 32, 20] ![32, 20, 36, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_27_11 : GridTree := .split 3 20 sharpLeaf26_237 sharpLeaf26_236
theorem sharpSub26_27_11_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 16] ![32, 20, 36, 24] sharpSub26_27_11 := by
  change (![28, 16, 32, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 20, 36, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 16] (Function.update ![32, 20, 36, 24] (3 : I) 20) sharpLeaf26_237 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 32, 16] (3 : I) 20) ![32, 20, 36, 24] sharpLeaf26_236
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 36, 24] : IV) (3 : I) 20 = ![32, 20, 36, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_237_ok
  · have eq : Function.update (![28, 16, 32, 16] : IV) (3 : I) 20 = ![28, 16, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_236_ok

def sharpLeaf26_235 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_235_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 36, 16] ![32, 20, 40, 24] sharpLeaf26_235 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 36, 16] ![32, 20, 40, 24] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_27_13 : GridTree := .split 2 36 sharpSub26_27_11 sharpLeaf26_235
theorem sharpSub26_27_13_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 16] ![32, 20, 40, 24] sharpSub26_27_13 := by
  change (![28, 16, 32, 16] : IV) (2 : I) ≤ 36 ∧ 36 ≤ (![32, 20, 40, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 16] (Function.update ![32, 20, 40, 24] (2 : I) 36) sharpSub26_27_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 32, 16] (2 : I) 36) ![32, 20, 40, 24] sharpLeaf26_235
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 40, 24] : IV) (2 : I) 36 = ![32, 20, 36, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_27_11_ok
  · have eq : Function.update (![28, 16, 32, 16] : IV) (2 : I) 36 = ![28, 16, 36, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_235_ok

def sharpLeaf26_234 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_234_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 32, 16] ![32, 24, 40, 24] sharpLeaf26_234 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 32, 16] ![32, 24, 40, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_27_15 : GridTree := .split 1 20 sharpSub26_27_13 sharpLeaf26_234
theorem sharpSub26_27_15_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 16] ![32, 24, 40, 24] sharpSub26_27_15 := by
  change (![28, 16, 32, 16] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 40, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 16] (Function.update ![32, 24, 40, 24] (1 : I) 20) sharpSub26_27_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 32, 16] (1 : I) 20) ![32, 24, 40, 24] sharpLeaf26_234
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 40, 24] : IV) (1 : I) 20 = ![32, 20, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_27_13_ok
  · have eq : Function.update (![28, 16, 32, 16] : IV) (1 : I) 20 = ![28, 20, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_234_ok

def sharpSub26_27_16 : GridTree := .split 0 28 sharpSub26_27_8 sharpSub26_27_15
theorem sharpSub26_27_16_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] ![32, 24, 40, 24] sharpSub26_27_16 := by
  change (![24, 16, 32, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 40, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![32, 24, 40, 24] (0 : I) 28) sharpSub26_27_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (0 : I) 28) ![32, 24, 40, 24] sharpSub26_27_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 40, 24] : IV) (0 : I) 28 = ![28, 24, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_27_8_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (0 : I) 28 = ![28, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_27_15_ok

end MathProofs.ConcaveCoverage.Box
