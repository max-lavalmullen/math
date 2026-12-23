import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_278 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_278_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![26, 28, 20, 36] sharpLeaf26_278 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![26, 28, 20, 36] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_277 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_277_ok : tree19 sharpRay26 (1 : ℤ) ![26, 24, 16, 32] ![28, 28, 20, 36] sharpLeaf26_277 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 24, 16, 32] ![28, 28, 20, 36] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_21_2 : GridTree := .split 0 26 sharpLeaf26_278 sharpLeaf26_277
theorem sharpSub26_21_2_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![28, 28, 20, 36] sharpSub26_21_2 := by
  change (![24, 24, 16, 32] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 28, 20, 36] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] (Function.update ![28, 28, 20, 36] (0 : I) 26) sharpLeaf26_278 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 32] (0 : I) 26) ![28, 28, 20, 36] sharpLeaf26_277
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 20, 36] : IV) (0 : I) 26 = ![26, 28, 20, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_278_ok
  · have eq : Function.update (![24, 24, 16, 32] : IV) (0 : I) 26 = ![26, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_277_ok

def sharpLeaf26_276 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_276_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 36] ![28, 28, 20, 40] sharpLeaf26_276 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 16, 36] ![28, 28, 20, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_21_4 : GridTree := .split 3 36 sharpSub26_21_2 sharpLeaf26_276
theorem sharpSub26_21_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![28, 28, 20, 40] sharpSub26_21_4 := by
  change (![24, 24, 16, 32] : IV) (3 : I) ≤ 36 ∧ 36 ≤ (![28, 28, 20, 40] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] (Function.update ![28, 28, 20, 40] (3 : I) 36) sharpSub26_21_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 32] (3 : I) 36) ![28, 28, 20, 40] sharpLeaf26_276
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 20, 40] : IV) (3 : I) 36 = ![28, 28, 20, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_21_2_ok
  · have eq : Function.update (![24, 24, 16, 32] : IV) (3 : I) 36 = ![24, 24, 16, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_276_ok

def sharpLeaf26_275 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_275_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 20, 32] ![28, 28, 24, 40] sharpLeaf26_275 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 20, 32] ![28, 28, 24, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_21_6 : GridTree := .split 2 20 sharpSub26_21_4 sharpLeaf26_275
theorem sharpSub26_21_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![28, 28, 24, 40] sharpSub26_21_6 := by
  change (![24, 24, 16, 32] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 28, 24, 40] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] (Function.update ![28, 28, 24, 40] (2 : I) 20) sharpSub26_21_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 32] (2 : I) 20) ![28, 28, 24, 40] sharpLeaf26_275
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 24, 40] : IV) (2 : I) 20 = ![28, 28, 20, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_21_4_ok
  · have eq : Function.update (![24, 24, 16, 32] : IV) (2 : I) 20 = ![24, 24, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_275_ok

def sharpLeaf26_274 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_274_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 32] ![28, 32, 24, 40] sharpLeaf26_274 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 16, 32] ![28, 32, 24, 40] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_21_8 : GridTree := .split 1 28 sharpSub26_21_6 sharpLeaf26_274
theorem sharpSub26_21_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![28, 32, 24, 40] sharpSub26_21_8 := by
  change (![24, 24, 16, 32] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 24, 40] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] (Function.update ![28, 32, 24, 40] (1 : I) 28) sharpSub26_21_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 32] (1 : I) 28) ![28, 32, 24, 40] sharpLeaf26_274
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 24, 40] : IV) (1 : I) 28 = ![28, 28, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_21_6_ok
  · have eq : Function.update (![24, 24, 16, 32] : IV) (1 : I) 28 = ![24, 28, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_274_ok

def sharpLeaf26_273 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_273_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 32] ![32, 32, 24, 40] sharpLeaf26_273 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 16, 32] ![32, 32, 24, 40] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_21_10 : GridTree := .split 0 28 sharpSub26_21_8 sharpLeaf26_273
theorem sharpSub26_21_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![32, 32, 24, 40] sharpSub26_21_10 := by
  change (![24, 24, 16, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 24, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] (Function.update ![32, 32, 24, 40] (0 : I) 28) sharpSub26_21_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 32] (0 : I) 28) ![32, 32, 24, 40] sharpLeaf26_273
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 40] : IV) (0 : I) 28 = ![28, 32, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_21_8_ok
  · have eq : Function.update (![24, 24, 16, 32] : IV) (0 : I) 28 = ![28, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_273_ok

def sharpLeaf26_272 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_272_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 40] ![32, 32, 24, 48] sharpLeaf26_272 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 16, 40] ![32, 32, 24, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_21_12 : GridTree := .split 3 40 sharpSub26_21_10 sharpLeaf26_272
theorem sharpSub26_21_12_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![32, 32, 24, 48] sharpSub26_21_12 := by
  change (![24, 24, 16, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 32, 24, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] (Function.update ![32, 32, 24, 48] (3 : I) 40) sharpSub26_21_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 32] (3 : I) 40) ![32, 32, 24, 48] sharpLeaf26_272
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 48] : IV) (3 : I) 40 = ![32, 32, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_21_10_ok
  · have eq : Function.update (![24, 24, 16, 32] : IV) (3 : I) 40 = ![24, 24, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_272_ok

def sharpLeaf26_271 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_271_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 32] ![32, 32, 32, 48] sharpLeaf26_271 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 24, 32] ![32, 32, 32, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_21_14 : GridTree := .split 2 24 sharpSub26_21_12 sharpLeaf26_271
theorem sharpSub26_21_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] ![32, 32, 32, 48] sharpSub26_21_14 := by
  change (![24, 24, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 32] (Function.update ![32, 32, 32, 48] (2 : I) 24) sharpSub26_21_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 32] (2 : I) 24) ![32, 32, 32, 48] sharpLeaf26_271
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 48] : IV) (2 : I) 24 = ![32, 32, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_21_12_ok
  · have eq : Function.update (![24, 24, 16, 32] : IV) (2 : I) 24 = ![24, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_271_ok

end MathProofs.ConcaveCoverage.Box
