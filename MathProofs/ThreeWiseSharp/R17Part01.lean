import MathProofs.ThreeWiseSharp.Ray17

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf17_49 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_49_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 16, 48, 16] sharpLeaf17_49 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 16, 48, 16] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_48 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_48_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 16] ![8, 8, 40, 32] sharpLeaf17_48 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 32, 16] ![8, 8, 40, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_47 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_47_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 40, 16] ![8, 8, 48, 32] sharpLeaf17_47 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 40, 16] ![8, 8, 48, 32] (some (5 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_1_3 : GridTree := .split 2 40 sharpLeaf17_48 sharpLeaf17_47
theorem sharpSub17_1_3_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 16] ![8, 8, 48, 32] sharpSub17_1_3 := by
  change (![0, 0, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![8, 8, 48, 32] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 16] (Function.update ![8, 8, 48, 32] (2 : I) 40) sharpLeaf17_48 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 32, 16] (2 : I) 40) ![8, 8, 48, 32] sharpLeaf17_47
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![8, 8, 48, 32] : IV) (2 : I) 40 = ![8, 8, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_48_ok
  · have eq : Function.update (![0, 0, 32, 16] : IV) (2 : I) 40 = ![0, 0, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_47_ok

def sharpLeaf17_46 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_46_ok : tree19 sharpRay17 (1 : ℤ) ![0, 8, 32, 16] ![8, 16, 48, 32] sharpLeaf17_46 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 8, 32, 16] ![8, 16, 48, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpSub17_1_5 : GridTree := .split 1 8 sharpSub17_1_3 sharpLeaf17_46
theorem sharpSub17_1_5_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 16] ![8, 16, 48, 32] sharpSub17_1_5 := by
  change (![0, 0, 32, 16] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![8, 16, 48, 32] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 16] (Function.update ![8, 16, 48, 32] (1 : I) 8) sharpSub17_1_3 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 32, 16] (1 : I) 8) ![8, 16, 48, 32] sharpLeaf17_46
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![8, 16, 48, 32] : IV) (1 : I) 8 = ![8, 8, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_3_ok
  · have eq : Function.update (![0, 0, 32, 16] : IV) (1 : I) 8 = ![0, 8, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_46_ok

def sharpLeaf17_45 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_45_ok : tree19 sharpRay17 (1 : ℤ) ![8, 0, 32, 16] ![16, 16, 48, 32] sharpLeaf17_45 := by
  change leaf19 sharpRay17 (1 : ℤ) ![8, 0, 32, 16] ![16, 16, 48, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpSub17_1_7 : GridTree := .split 0 8 sharpSub17_1_5 sharpLeaf17_45
theorem sharpSub17_1_7_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 16] ![16, 16, 48, 32] sharpSub17_1_7 := by
  change (![0, 0, 32, 16] : IV) (0 : I) ≤ 8 ∧ 8 ≤ (![16, 16, 48, 32] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 16] (Function.update ![16, 16, 48, 32] (0 : I) 8) sharpSub17_1_5 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 32, 16] (0 : I) 8) ![16, 16, 48, 32] sharpLeaf17_45
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 48, 32] : IV) (0 : I) 8 = ![8, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_5_ok
  · have eq : Function.update (![0, 0, 32, 16] : IV) (0 : I) 8 = ![8, 0, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_45_ok

def sharpSub17_1_8 : GridTree := .split 3 16 sharpLeaf17_49 sharpSub17_1_7
theorem sharpSub17_1_8_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 16, 48, 32] sharpSub17_1_8 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![16, 16, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![16, 16, 48, 32] (3 : I) 16) sharpLeaf17_49 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 16) ![16, 16, 48, 32] sharpSub17_1_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 48, 32] : IV) (3 : I) 16 = ![16, 16, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_49_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 16 = ![0, 0, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_7_ok

def sharpLeaf17_44 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_44_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 48, 0] ![16, 16, 64, 32] sharpLeaf17_44 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 48, 0] ![16, 16, 64, 32] (some (5 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_1_10 : GridTree := .split 2 48 sharpSub17_1_8 sharpLeaf17_44
theorem sharpSub17_1_10_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 16, 64, 32] sharpSub17_1_10 := by
  change (![0, 0, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 16, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![16, 16, 64, 32] (2 : I) 48) sharpSub17_1_8 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (2 : I) 48) ![16, 16, 64, 32] sharpLeaf17_44
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 64, 32] : IV) (2 : I) 48 = ![16, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_8_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (2 : I) 48 = ![0, 0, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_44_ok

def sharpLeaf17_43 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_43_ok : tree19 sharpRay17 (1 : ℤ) ![0, 16, 32, 0] ![16, 32, 64, 32] sharpLeaf17_43 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 16, 32, 0] ![16, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpSub17_1_12 : GridTree := .split 1 16 sharpSub17_1_10 sharpLeaf17_43
theorem sharpSub17_1_12_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 32, 64, 32] sharpSub17_1_12 := by
  change (![0, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![16, 32, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![16, 32, 64, 32] (1 : I) 16) sharpSub17_1_10 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (1 : I) 16) ![16, 32, 64, 32] sharpLeaf17_43
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 64, 32] : IV) (1 : I) 16 = ![16, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_10_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (1 : I) 16 = ![0, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_43_ok

def sharpLeaf17_42 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_42_ok : tree19 sharpRay17 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 64, 32] sharpLeaf17_42 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_41 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_41_ok : tree19 sharpRay17 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 48, 32] sharpLeaf17_41 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 48, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_40 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_40_ok : tree19 sharpRay17 (1 : ℤ) ![16, 16, 48, 0] ![32, 32, 64, 32] sharpLeaf17_40 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 16, 48, 0] ![32, 32, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_1_16 : GridTree := .split 2 48 sharpLeaf17_41 sharpLeaf17_40
theorem sharpSub17_1_16_ok : tree19 sharpRay17 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 64, 32] sharpSub17_1_16 := by
  change (![16, 16, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 16, 32, 0] (Function.update ![32, 32, 64, 32] (2 : I) 48) sharpLeaf17_41 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 16, 32, 0] (2 : I) 48) ![32, 32, 64, 32] sharpLeaf17_40
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (2 : I) 48 = ![32, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_41_ok
  · have eq : Function.update (![16, 16, 32, 0] : IV) (2 : I) 48 = ![16, 16, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_40_ok

def sharpSub17_1_17 : GridTree := .split 1 16 sharpLeaf17_42 sharpSub17_1_16
theorem sharpSub17_1_17_ok : tree19 sharpRay17 (1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] sharpSub17_1_17 := by
  change (![16, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 0, 32, 0] (Function.update ![32, 32, 64, 32] (1 : I) 16) sharpLeaf17_42 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 0, 32, 0] (1 : I) 16) ![32, 32, 64, 32] sharpSub17_1_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (1 : I) 16 = ![32, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_42_ok
  · have eq : Function.update (![16, 0, 32, 0] : IV) (1 : I) 16 = ![16, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_16_ok

def sharpSub17_1_18 : GridTree := .split 0 16 sharpSub17_1_12 sharpSub17_1_17
theorem sharpSub17_1_18_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] sharpSub17_1_18 := by
  change (![0, 0, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 32] (0 : I) 16) sharpSub17_1_12 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (0 : I) 16) ![32, 32, 64, 32] sharpSub17_1_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (0 : I) 16 = ![16, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_12_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (0 : I) 16 = ![16, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_17_ok

def sharpLeaf17_39 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_39_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] sharpLeaf17_39 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] (some (5 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_1_20 : GridTree := .split 3 32 sharpSub17_1_18 sharpLeaf17_39
theorem sharpSub17_1_20_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 64] sharpSub17_1_20 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) sharpSub17_1_18 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] sharpLeaf17_39
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_18_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_39_ok

end MathProofs.ConcaveCoverage.Box
