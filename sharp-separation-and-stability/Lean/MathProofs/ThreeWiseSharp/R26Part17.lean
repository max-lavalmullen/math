import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_312 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_312_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 32] ![24, 32, 16, 48] sharpLeaf26_312 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 0, 32] ![24, 32, 16, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_311 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_311_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 0, 32] ![32, 24, 8, 48] sharpLeaf26_311 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 0, 32] ![32, 24, 8, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_310 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_310_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 8, 32] ![28, 24, 16, 40] sharpLeaf26_310 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 8, 32] ![28, 24, 16, 40] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_309 : GridTree := .leaf (some (6 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_309_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 8, 32] ![32, 24, 16, 40] sharpLeaf26_309 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 8, 32] ![32, 24, 16, 40] (some (6 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_17_4 : GridTree := .split 0 28 sharpLeaf26_310 sharpLeaf26_309
theorem sharpSub26_17_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 8, 32] ![32, 24, 16, 40] sharpSub26_17_4 := by
  change (![24, 16, 8, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 16, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 8, 32] (Function.update ![32, 24, 16, 40] (0 : I) 28) sharpLeaf26_310 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 8, 32] (0 : I) 28) ![32, 24, 16, 40] sharpLeaf26_309
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 16, 40] : IV) (0 : I) 28 = ![28, 24, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_310_ok
  · have eq : Function.update (![24, 16, 8, 32] : IV) (0 : I) 28 = ![28, 16, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_309_ok

def sharpLeaf26_308 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_308_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 8, 40] ![32, 24, 16, 48] sharpLeaf26_308 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 8, 40] ![32, 24, 16, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_17_6 : GridTree := .split 3 40 sharpSub26_17_4 sharpLeaf26_308
theorem sharpSub26_17_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 8, 32] ![32, 24, 16, 48] sharpSub26_17_6 := by
  change (![24, 16, 8, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 24, 16, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 8, 32] (Function.update ![32, 24, 16, 48] (3 : I) 40) sharpSub26_17_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 8, 32] (3 : I) 40) ![32, 24, 16, 48] sharpLeaf26_308
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 16, 48] : IV) (3 : I) 40 = ![32, 24, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_4_ok
  · have eq : Function.update (![24, 16, 8, 32] : IV) (3 : I) 40 = ![24, 16, 8, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_308_ok

def sharpSub26_17_7 : GridTree := .split 2 8 sharpLeaf26_311 sharpSub26_17_6
theorem sharpSub26_17_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 0, 32] ![32, 24, 16, 48] sharpSub26_17_7 := by
  change (![24, 16, 0, 32] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![32, 24, 16, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 0, 32] (Function.update ![32, 24, 16, 48] (2 : I) 8) sharpLeaf26_311 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 0, 32] (2 : I) 8) ![32, 24, 16, 48] sharpSub26_17_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 16, 48] : IV) (2 : I) 8 = ![32, 24, 8, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_311_ok
  · have eq : Function.update (![24, 16, 0, 32] : IV) (2 : I) 8 = ![24, 16, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_6_ok

def sharpLeaf26_307 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_307_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 0, 32] ![32, 32, 8, 48] sharpLeaf26_307 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 0, 32] ![32, 32, 8, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_306 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_306_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 32] ![28, 32, 16, 40] sharpLeaf26_306 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 8, 32] ![28, 32, 16, 40] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_305 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_305_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 8, 32] ![32, 32, 16, 40] sharpLeaf26_305 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 8, 32] ![32, 32, 16, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_17_11 : GridTree := .split 0 28 sharpLeaf26_306 sharpLeaf26_305
theorem sharpSub26_17_11_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 32] ![32, 32, 16, 40] sharpSub26_17_11 := by
  change (![24, 24, 8, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 16, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 32] (Function.update ![32, 32, 16, 40] (0 : I) 28) sharpLeaf26_306 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 8, 32] (0 : I) 28) ![32, 32, 16, 40] sharpLeaf26_305
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 40] : IV) (0 : I) 28 = ![28, 32, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_306_ok
  · have eq : Function.update (![24, 24, 8, 32] : IV) (0 : I) 28 = ![28, 24, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_305_ok

def sharpLeaf26_304 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_304_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 40] ![32, 32, 16, 48] sharpLeaf26_304 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 8, 40] ![32, 32, 16, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_17_13 : GridTree := .split 3 40 sharpSub26_17_11 sharpLeaf26_304
theorem sharpSub26_17_13_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 32] ![32, 32, 16, 48] sharpSub26_17_13 := by
  change (![24, 24, 8, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 32, 16, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 32] (Function.update ![32, 32, 16, 48] (3 : I) 40) sharpSub26_17_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 8, 32] (3 : I) 40) ![32, 32, 16, 48] sharpLeaf26_304
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 48] : IV) (3 : I) 40 = ![32, 32, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_11_ok
  · have eq : Function.update (![24, 24, 8, 32] : IV) (3 : I) 40 = ![24, 24, 8, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_304_ok

def sharpSub26_17_14 : GridTree := .split 2 8 sharpLeaf26_307 sharpSub26_17_13
theorem sharpSub26_17_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 0, 32] ![32, 32, 16, 48] sharpSub26_17_14 := by
  change (![24, 24, 0, 32] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![32, 32, 16, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 0, 32] (Function.update ![32, 32, 16, 48] (2 : I) 8) sharpLeaf26_307 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 0, 32] (2 : I) 8) ![32, 32, 16, 48] sharpSub26_17_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 48] : IV) (2 : I) 8 = ![32, 32, 8, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_307_ok
  · have eq : Function.update (![24, 24, 0, 32] : IV) (2 : I) 8 = ![24, 24, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_13_ok

def sharpSub26_17_15 : GridTree := .split 1 24 sharpSub26_17_7 sharpSub26_17_14
theorem sharpSub26_17_15_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 0, 32] ![32, 32, 16, 48] sharpSub26_17_15 := by
  change (![24, 16, 0, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 16, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 0, 32] (Function.update ![32, 32, 16, 48] (1 : I) 24) sharpSub26_17_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 0, 32] (1 : I) 24) ![32, 32, 16, 48] sharpSub26_17_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 48] : IV) (1 : I) 24 = ![32, 24, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_7_ok
  · have eq : Function.update (![24, 16, 0, 32] : IV) (1 : I) 24 = ![24, 24, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_14_ok

def sharpSub26_17_16 : GridTree := .split 0 24 sharpLeaf26_312 sharpSub26_17_15
theorem sharpSub26_17_16_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 32] ![32, 32, 16, 48] sharpSub26_17_16 := by
  change (![16, 16, 0, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 16, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 32] (Function.update ![32, 32, 16, 48] (0 : I) 24) sharpLeaf26_312 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 0, 32] (0 : I) 24) ![32, 32, 16, 48] sharpSub26_17_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 48] : IV) (0 : I) 24 = ![24, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_312_ok
  · have eq : Function.update (![16, 16, 0, 32] : IV) (0 : I) 24 = ![24, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_15_ok

def sharpLeaf26_303 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_303_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 48] ![32, 32, 16, 64] sharpLeaf26_303 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 0, 48] ![32, 32, 16, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_17_18 : GridTree := .split 3 48 sharpSub26_17_16 sharpLeaf26_303
theorem sharpSub26_17_18_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 32] ![32, 32, 16, 64] sharpSub26_17_18 := by
  change (![16, 16, 0, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 16, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 32] (Function.update ![32, 32, 16, 64] (3 : I) 48) sharpSub26_17_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 0, 32] (3 : I) 48) ![32, 32, 16, 64] sharpLeaf26_303
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 64] : IV) (3 : I) 48 = ![32, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_16_ok
  · have eq : Function.update (![16, 16, 0, 32] : IV) (3 : I) 48 = ![16, 16, 0, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_303_ok

end MathProofs.ConcaveCoverage.Box
