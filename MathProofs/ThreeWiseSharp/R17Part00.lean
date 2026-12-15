import MathProofs.ThreeWiseSharp.Ray17

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf17_61 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_61_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] sharpLeaf17_61 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_60 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_60_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 32] ![16, 16, 16, 64] sharpLeaf17_60 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 0, 32] ![16, 16, 16, 64] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_59 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_59_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] ![8, 8, 24, 48] sharpLeaf17_59 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] ![8, 8, 24, 48] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_58 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_58_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 24, 32] ![8, 8, 32, 40] sharpLeaf17_58 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 24, 32] ![8, 8, 32, 40] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_57 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_57_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 24, 40] ![8, 8, 32, 48] sharpLeaf17_57 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 24, 40] ![8, 8, 32, 48] (some (5 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_0_5 : GridTree := .split 3 40 sharpLeaf17_58 sharpLeaf17_57
theorem sharpSub17_0_5_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 24, 32] ![8, 8, 32, 48] sharpSub17_0_5 := by
  change (![0, 0, 24, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![8, 8, 32, 48] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 24, 32] (Function.update ![8, 8, 32, 48] (3 : I) 40) sharpLeaf17_58 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 24, 32] (3 : I) 40) ![8, 8, 32, 48] sharpLeaf17_57
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![8, 8, 32, 48] : IV) (3 : I) 40 = ![8, 8, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_58_ok
  · have eq : Function.update (![0, 0, 24, 32] : IV) (3 : I) 40 = ![0, 0, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_57_ok

def sharpSub17_0_6 : GridTree := .split 2 24 sharpLeaf17_59 sharpSub17_0_5
theorem sharpSub17_0_6_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] ![8, 8, 32, 48] sharpSub17_0_6 := by
  change (![0, 0, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![8, 8, 32, 48] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] (Function.update ![8, 8, 32, 48] (2 : I) 24) sharpLeaf17_59 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 16, 32] (2 : I) 24) ![8, 8, 32, 48] sharpSub17_0_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![8, 8, 32, 48] : IV) (2 : I) 24 = ![8, 8, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_59_ok
  · have eq : Function.update (![0, 0, 16, 32] : IV) (2 : I) 24 = ![0, 0, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_5_ok

def sharpLeaf17_56 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_56_ok : tree19 sharpRay17 (1 : ℤ) ![0, 8, 16, 32] ![8, 16, 32, 48] sharpLeaf17_56 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 8, 16, 32] ![8, 16, 32, 48] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpSub17_0_8 : GridTree := .split 1 8 sharpSub17_0_6 sharpLeaf17_56
theorem sharpSub17_0_8_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] ![8, 16, 32, 48] sharpSub17_0_8 := by
  change (![0, 0, 16, 32] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![8, 16, 32, 48] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] (Function.update ![8, 16, 32, 48] (1 : I) 8) sharpSub17_0_6 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 16, 32] (1 : I) 8) ![8, 16, 32, 48] sharpLeaf17_56
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![8, 16, 32, 48] : IV) (1 : I) 8 = ![8, 8, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_6_ok
  · have eq : Function.update (![0, 0, 16, 32] : IV) (1 : I) 8 = ![0, 8, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_56_ok

def sharpLeaf17_55 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_55_ok : tree19 sharpRay17 (1 : ℤ) ![8, 0, 16, 32] ![16, 16, 32, 48] sharpLeaf17_55 := by
  change leaf19 sharpRay17 (1 : ℤ) ![8, 0, 16, 32] ![16, 16, 32, 48] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpSub17_0_10 : GridTree := .split 0 8 sharpSub17_0_8 sharpLeaf17_55
theorem sharpSub17_0_10_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] ![16, 16, 32, 48] sharpSub17_0_10 := by
  change (![0, 0, 16, 32] : IV) (0 : I) ≤ 8 ∧ 8 ≤ (![16, 16, 32, 48] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] (Function.update ![16, 16, 32, 48] (0 : I) 8) sharpSub17_0_8 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 16, 32] (0 : I) 8) ![16, 16, 32, 48] sharpLeaf17_55
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 32, 48] : IV) (0 : I) 8 = ![8, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_8_ok
  · have eq : Function.update (![0, 0, 16, 32] : IV) (0 : I) 8 = ![8, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_55_ok

def sharpLeaf17_54 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_54_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 48] ![16, 16, 32, 64] sharpLeaf17_54 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 0, 16, 48] ![16, 16, 32, 64] (some (5 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_0_12 : GridTree := .split 3 48 sharpSub17_0_10 sharpLeaf17_54
theorem sharpSub17_0_12_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] ![16, 16, 32, 64] sharpSub17_0_12 := by
  change (![0, 0, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 16, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 16, 32] (Function.update ![16, 16, 32, 64] (3 : I) 48) sharpSub17_0_10 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 16, 32] (3 : I) 48) ![16, 16, 32, 64] sharpLeaf17_54
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 32, 64] : IV) (3 : I) 48 = ![16, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_10_ok
  · have eq : Function.update (![0, 0, 16, 32] : IV) (3 : I) 48 = ![0, 0, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_54_ok

def sharpSub17_0_13 : GridTree := .split 2 16 sharpLeaf17_60 sharpSub17_0_12
theorem sharpSub17_0_13_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 32] ![16, 16, 32, 64] sharpSub17_0_13 := by
  change (![0, 0, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![16, 16, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 32] (Function.update ![16, 16, 32, 64] (2 : I) 16) sharpLeaf17_60 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 0, 32] (2 : I) 16) ![16, 16, 32, 64] sharpSub17_0_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 32, 64] : IV) (2 : I) 16 = ![16, 16, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_60_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (2 : I) 16 = ![0, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_12_ok

def sharpLeaf17_53 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_53_ok : tree19 sharpRay17 (1 : ℤ) ![0, 16, 0, 32] ![16, 32, 32, 64] sharpLeaf17_53 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 16, 0, 32] ![16, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpSub17_0_15 : GridTree := .split 1 16 sharpSub17_0_13 sharpLeaf17_53
theorem sharpSub17_0_15_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 32] ![16, 32, 32, 64] sharpSub17_0_15 := by
  change (![0, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![16, 32, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 32] (Function.update ![16, 32, 32, 64] (1 : I) 16) sharpSub17_0_13 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 0, 32] (1 : I) 16) ![16, 32, 32, 64] sharpLeaf17_53
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 32, 64] : IV) (1 : I) 16 = ![16, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_13_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (1 : I) 16 = ![0, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_53_ok

def sharpLeaf17_52 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_52_ok : tree19 sharpRay17 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 32, 64] sharpLeaf17_52 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_51 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_51_ok : tree19 sharpRay17 (1 : ℤ) ![16, 16, 0, 32] ![32, 32, 16, 64] sharpLeaf17_51 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 16, 0, 32] ![32, 32, 16, 64] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_50 : GridTree := .leaf (some (6 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_50_ok : tree19 sharpRay17 (1 : ℤ) ![16, 16, 16, 32] ![32, 32, 32, 64] sharpLeaf17_50 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 16, 16, 32] ![32, 32, 32, 64] (some (6 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_0_19 : GridTree := .split 2 16 sharpLeaf17_51 sharpLeaf17_50
theorem sharpSub17_0_19_ok : tree19 sharpRay17 (1 : ℤ) ![16, 16, 0, 32] ![32, 32, 32, 64] sharpSub17_0_19 := by
  change (![16, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 16, 0, 32] (Function.update ![32, 32, 32, 64] (2 : I) 16) sharpLeaf17_51 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 16, 0, 32] (2 : I) 16) ![32, 32, 32, 64] sharpLeaf17_50
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (2 : I) 16 = ![32, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_51_ok
  · have eq : Function.update (![16, 16, 0, 32] : IV) (2 : I) 16 = ![16, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_50_ok

def sharpSub17_0_20 : GridTree := .split 1 16 sharpLeaf17_52 sharpSub17_0_19
theorem sharpSub17_0_20_ok : tree19 sharpRay17 (1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] sharpSub17_0_20 := by
  change (![16, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 0, 0, 32] (Function.update ![32, 32, 32, 64] (1 : I) 16) sharpLeaf17_52 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 0, 0, 32] (1 : I) 16) ![32, 32, 32, 64] sharpSub17_0_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (1 : I) 16 = ![32, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_52_ok
  · have eq : Function.update (![16, 0, 0, 32] : IV) (1 : I) 16 = ![16, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_19_ok

def sharpSub17_0_21 : GridTree := .split 0 16 sharpSub17_0_15 sharpSub17_0_20
theorem sharpSub17_0_21_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] sharpSub17_0_21 := by
  change (![0, 0, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 32] (Function.update ![32, 32, 32, 64] (0 : I) 16) sharpSub17_0_15 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 0, 32] (0 : I) 16) ![32, 32, 32, 64] sharpSub17_0_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (0 : I) 16 = ![16, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_15_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (0 : I) 16 = ![16, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_20_ok

def sharpSub17_0_22 : GridTree := .split 3 32 sharpLeaf17_61 sharpSub17_0_21
theorem sharpSub17_0_22_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 64] sharpSub17_0_22 := by
  change (![0, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) sharpLeaf17_61 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] sharpSub17_0_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_61_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_21_ok

end MathProofs.ConcaveCoverage.Box
