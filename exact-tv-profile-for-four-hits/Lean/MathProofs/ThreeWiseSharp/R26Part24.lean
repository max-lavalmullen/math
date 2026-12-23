import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_267 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_267_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 48, 16] sharpLeaf26_267 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 48, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_266 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_266_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 16] ![24, 16, 48, 32] sharpLeaf26_266 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 32, 16] ![24, 16, 48, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_265 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_265_ok : tree19 sharpRay26 (1 : ℤ) ![24, 0, 32, 16] ![32, 8, 48, 32] sharpLeaf26_265 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 0, 32, 16] ![32, 8, 48, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpLeaf26_264 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_264_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 16] ![28, 16, 40, 24] sharpLeaf26_264 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 8, 32, 16] ![28, 16, 40, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_263 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_263_ok : tree19 sharpRay26 (1 : ℤ) ![28, 8, 32, 16] ![32, 16, 40, 24] sharpLeaf26_263 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 8, 32, 16] ![32, 16, 40, 24] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_24_5 : GridTree := .split 0 28 sharpLeaf26_264 sharpLeaf26_263
theorem sharpSub26_24_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 16] ![32, 16, 40, 24] sharpSub26_24_5 := by
  change (![24, 8, 32, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 16, 40, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 16] (Function.update ![32, 16, 40, 24] (0 : I) 28) sharpLeaf26_264 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 32, 16] (0 : I) 28) ![32, 16, 40, 24] sharpLeaf26_263
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 40, 24] : IV) (0 : I) 28 = ![28, 16, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_264_ok
  · have eq : Function.update (![24, 8, 32, 16] : IV) (0 : I) 28 = ![28, 8, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_263_ok

def sharpLeaf26_262 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_262_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 24] ![28, 16, 40, 32] sharpLeaf26_262 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 8, 32, 24] ![28, 16, 40, 32] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_261 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_261_ok : tree19 sharpRay26 (1 : ℤ) ![28, 8, 32, 24] ![32, 16, 40, 32] sharpLeaf26_261 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 8, 32, 24] ![32, 16, 40, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_24_8 : GridTree := .split 0 28 sharpLeaf26_262 sharpLeaf26_261
theorem sharpSub26_24_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 24] ![32, 16, 40, 32] sharpSub26_24_8 := by
  change (![24, 8, 32, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 16, 40, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 24] (Function.update ![32, 16, 40, 32] (0 : I) 28) sharpLeaf26_262 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 32, 24] (0 : I) 28) ![32, 16, 40, 32] sharpLeaf26_261
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 40, 32] : IV) (0 : I) 28 = ![28, 16, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_262_ok
  · have eq : Function.update (![24, 8, 32, 24] : IV) (0 : I) 28 = ![28, 8, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_261_ok

def sharpSub26_24_9 : GridTree := .split 3 24 sharpSub26_24_5 sharpSub26_24_8
theorem sharpSub26_24_9_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 16] ![32, 16, 40, 32] sharpSub26_24_9 := by
  change (![24, 8, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 40, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 16] (Function.update ![32, 16, 40, 32] (3 : I) 24) sharpSub26_24_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 32, 16] (3 : I) 24) ![32, 16, 40, 32] sharpSub26_24_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 40, 32] : IV) (3 : I) 24 = ![32, 16, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_24_5_ok
  · have eq : Function.update (![24, 8, 32, 16] : IV) (3 : I) 24 = ![24, 8, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_24_8_ok

def sharpLeaf26_260 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_260_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 40, 16] ![32, 16, 48, 32] sharpLeaf26_260 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 8, 40, 16] ![32, 16, 48, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_24_11 : GridTree := .split 2 40 sharpSub26_24_9 sharpLeaf26_260
theorem sharpSub26_24_11_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 16] ![32, 16, 48, 32] sharpSub26_24_11 := by
  change (![24, 8, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 16, 48, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 32, 16] (Function.update ![32, 16, 48, 32] (2 : I) 40) sharpSub26_24_9 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 32, 16] (2 : I) 40) ![32, 16, 48, 32] sharpLeaf26_260
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 32] : IV) (2 : I) 40 = ![32, 16, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_24_9_ok
  · have eq : Function.update (![24, 8, 32, 16] : IV) (2 : I) 40 = ![24, 8, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_260_ok

def sharpSub26_24_12 : GridTree := .split 1 8 sharpLeaf26_265 sharpSub26_24_11
theorem sharpSub26_24_12_ok : tree19 sharpRay26 (1 : ℤ) ![24, 0, 32, 16] ![32, 16, 48, 32] sharpSub26_24_12 := by
  change (![24, 0, 32, 16] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![32, 16, 48, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 0, 32, 16] (Function.update ![32, 16, 48, 32] (1 : I) 8) sharpLeaf26_265 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 0, 32, 16] (1 : I) 8) ![32, 16, 48, 32] sharpSub26_24_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 32] : IV) (1 : I) 8 = ![32, 8, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_265_ok
  · have eq : Function.update (![24, 0, 32, 16] : IV) (1 : I) 8 = ![24, 8, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_24_11_ok

def sharpSub26_24_13 : GridTree := .split 0 24 sharpLeaf26_266 sharpSub26_24_12
theorem sharpSub26_24_13_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 16] ![32, 16, 48, 32] sharpSub26_24_13 := by
  change (![16, 0, 32, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 48, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 16] (Function.update ![32, 16, 48, 32] (0 : I) 24) sharpLeaf26_266 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 16] (0 : I) 24) ![32, 16, 48, 32] sharpSub26_24_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 32] : IV) (0 : I) 24 = ![24, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_266_ok
  · have eq : Function.update (![16, 0, 32, 16] : IV) (0 : I) 24 = ![24, 0, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_24_12_ok

def sharpSub26_24_14 : GridTree := .split 3 16 sharpLeaf26_267 sharpSub26_24_13
theorem sharpSub26_24_14_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 48, 32] sharpSub26_24_14 := by
  change (![16, 0, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 16, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 0] (Function.update ![32, 16, 48, 32] (3 : I) 16) sharpLeaf26_267 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 0] (3 : I) 16) ![32, 16, 48, 32] sharpSub26_24_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 32] : IV) (3 : I) 16 = ![32, 16, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_267_ok
  · have eq : Function.update (![16, 0, 32, 0] : IV) (3 : I) 16 = ![16, 0, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_24_13_ok

def sharpLeaf26_259 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_259_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 48, 0] ![32, 16, 64, 32] sharpLeaf26_259 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 48, 0] ![32, 16, 64, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_24_16 : GridTree := .split 2 48 sharpSub26_24_14 sharpLeaf26_259
theorem sharpSub26_24_16_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 64, 32] sharpSub26_24_16 := by
  change (![16, 0, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 0] (Function.update ![32, 16, 64, 32] (2 : I) 48) sharpSub26_24_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 0] (2 : I) 48) ![32, 16, 64, 32] sharpLeaf26_259
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 64, 32] : IV) (2 : I) 48 = ![32, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_24_14_ok
  · have eq : Function.update (![16, 0, 32, 0] : IV) (2 : I) 48 = ![16, 0, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_259_ok

end MathProofs.ConcaveCoverage.Box
