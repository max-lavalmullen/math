import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_37 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_37_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 16, 64] sharpLeaf26_37 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 16, 64] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_36 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_36_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 32] ![40, 8, 32, 48] sharpLeaf26_36 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 16, 32] ![40, 8, 32, 48] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_35 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_35_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 32] ![40, 16, 32, 48] sharpLeaf26_35 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 8, 16, 32] ![40, 16, 32, 48] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_60_3 : GridTree := .split 1 8 sharpLeaf26_36 sharpLeaf26_35
theorem sharpSub26_60_3_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 32] ![40, 16, 32, 48] sharpSub26_60_3 := by
  change (![32, 0, 16, 32] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![40, 16, 32, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 32] (Function.update ![40, 16, 32, 48] (1 : I) 8) sharpLeaf26_36 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 16, 32] (1 : I) 8) ![40, 16, 32, 48] sharpLeaf26_35
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 48] : IV) (1 : I) 8 = ![40, 8, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_36_ok
  · have eq : Function.update (![32, 0, 16, 32] : IV) (1 : I) 8 = ![32, 8, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_35_ok

def sharpLeaf26_34 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_34_ok : tree19 sharpRay26 (1 : ℤ) ![40, 0, 16, 32] ![48, 16, 32, 48] sharpLeaf26_34 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 0, 16, 32] ![48, 16, 32, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_60_5 : GridTree := .split 0 40 sharpSub26_60_3 sharpLeaf26_34
theorem sharpSub26_60_5_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 32] ![48, 16, 32, 48] sharpSub26_60_5 := by
  change (![32, 0, 16, 32] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 32, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 32] (Function.update ![48, 16, 32, 48] (0 : I) 40) sharpSub26_60_3 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 16, 32] (0 : I) 40) ![48, 16, 32, 48] sharpLeaf26_34
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 48] : IV) (0 : I) 40 = ![40, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_3_ok
  · have eq : Function.update (![32, 0, 16, 32] : IV) (0 : I) 40 = ![40, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_34_ok

def sharpLeaf26_33 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_33_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 48] ![48, 16, 32, 64] sharpLeaf26_33 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 16, 48] ![48, 16, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_60_7 : GridTree := .split 3 48 sharpSub26_60_5 sharpLeaf26_33
theorem sharpSub26_60_7_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 32] ![48, 16, 32, 64] sharpSub26_60_7 := by
  change (![32, 0, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![48, 16, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 32] (Function.update ![48, 16, 32, 64] (3 : I) 48) sharpSub26_60_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 16, 32] (3 : I) 48) ![48, 16, 32, 64] sharpLeaf26_33
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 64] : IV) (3 : I) 48 = ![48, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_5_ok
  · have eq : Function.update (![32, 0, 16, 32] : IV) (3 : I) 48 = ![32, 0, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_33_ok

def sharpSub26_60_8 : GridTree := .split 2 16 sharpLeaf26_37 sharpSub26_60_7
theorem sharpSub26_60_8_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 32, 64] sharpSub26_60_8 := by
  change (![32, 0, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![48, 16, 32, 64] (2 : I) 16) sharpLeaf26_37 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 32] (2 : I) 16) ![48, 16, 32, 64] sharpSub26_60_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 64] : IV) (2 : I) 16 = ![48, 16, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_37_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (2 : I) 16 = ![32, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_7_ok

def sharpLeaf26_32 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_32_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] ![40, 24, 16, 48] sharpLeaf26_32 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] ![40, 24, 16, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_31 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_31_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 32] ![40, 32, 16, 48] sharpLeaf26_31 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 0, 32] ![40, 32, 16, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_60_11 : GridTree := .split 1 24 sharpLeaf26_32 sharpLeaf26_31
theorem sharpSub26_60_11_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] ![40, 32, 16, 48] sharpSub26_60_11 := by
  change (![32, 16, 0, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 16, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![40, 32, 16, 48] (1 : I) 24) sharpLeaf26_32 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 32] (1 : I) 24) ![40, 32, 16, 48] sharpLeaf26_31
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 48] : IV) (1 : I) 24 = ![40, 24, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_32_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (1 : I) 24 = ![32, 24, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_31_ok

def sharpLeaf26_30 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_30_ok : tree19 sharpRay26 (1 : ℤ) ![40, 16, 0, 32] ![48, 32, 16, 48] sharpLeaf26_30 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 16, 0, 32] ![48, 32, 16, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_60_13 : GridTree := .split 0 40 sharpSub26_60_11 sharpLeaf26_30
theorem sharpSub26_60_13_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 16, 48] sharpSub26_60_13 := by
  change (![32, 16, 0, 32] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 16, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![48, 32, 16, 48] (0 : I) 40) sharpSub26_60_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 32] (0 : I) 40) ![48, 32, 16, 48] sharpLeaf26_30
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 48] : IV) (0 : I) 40 = ![40, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_11_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (0 : I) 40 = ![40, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_30_ok

def sharpLeaf26_29 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_29_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 48] ![48, 32, 16, 64] sharpLeaf26_29 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 0, 48] ![48, 32, 16, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_60_15 : GridTree := .split 3 48 sharpSub26_60_13 sharpLeaf26_29
theorem sharpSub26_60_15_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 16, 64] sharpSub26_60_15 := by
  change (![32, 16, 0, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![48, 32, 16, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![48, 32, 16, 64] (3 : I) 48) sharpSub26_60_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 32] (3 : I) 48) ![48, 32, 16, 64] sharpLeaf26_29
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 64] : IV) (3 : I) 48 = ![48, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_13_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (3 : I) 48 = ![32, 16, 0, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_29_ok

def sharpLeaf26_28 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_28_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 32] ![48, 32, 32, 64] sharpLeaf26_28 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 16, 32] ![48, 32, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_60_17 : GridTree := .split 2 16 sharpSub26_60_15 sharpLeaf26_28
theorem sharpSub26_60_17_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 32, 64] sharpSub26_60_17 := by
  change (![32, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![48, 32, 32, 64] (2 : I) 16) sharpSub26_60_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 32] (2 : I) 16) ![48, 32, 32, 64] sharpLeaf26_28
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 64] : IV) (2 : I) 16 = ![48, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_15_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (2 : I) 16 = ![32, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_28_ok

def sharpSub26_60_18 : GridTree := .split 1 16 sharpSub26_60_8 sharpSub26_60_17
theorem sharpSub26_60_18_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 32] ![48, 32, 32, 64] sharpSub26_60_18 := by
  change (![32, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![48, 32, 32, 64] (1 : I) 16) sharpSub26_60_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 32] (1 : I) 16) ![48, 32, 32, 64] sharpSub26_60_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 64] : IV) (1 : I) 16 = ![48, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_8_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (1 : I) 16 = ![32, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_17_ok

def sharpLeaf26_27 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_27_ok : tree19 sharpRay26 (1 : ℤ) ![48, 0, 0, 32] ![64, 32, 32, 64] sharpLeaf26_27 := by
  change leaf19 sharpRay26 (1 : ℤ) ![48, 0, 0, 32] ![64, 32, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_60_20 : GridTree := .split 0 48 sharpSub26_60_18 sharpLeaf26_27
theorem sharpSub26_60_20_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] sharpSub26_60_20 := by
  change (![32, 0, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![64, 32, 32, 64] (0 : I) 48) sharpSub26_60_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 32] (0 : I) 48) ![64, 32, 32, 64] sharpLeaf26_27
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (0 : I) 48 = ![48, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_18_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (0 : I) 48 = ![48, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_27_ok

end MathProofs.ConcaveCoverage.Box
