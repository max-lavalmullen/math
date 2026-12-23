import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_104 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_104_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] ![8, 48, 48, 48] sharpLeaf26_104 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] ![8, 48, 48, 48] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_103 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_103_ok : tree19 sharpRay26 (1 : ℤ) ![8, 32, 32, 32] ![16, 48, 48, 48] sharpLeaf26_103 := by
  change leaf19 sharpRay26 (1 : ℤ) ![8, 32, 32, 32] ![16, 48, 48, 48] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_48_2 : GridTree := .split 0 8 sharpLeaf26_104 sharpLeaf26_103
theorem sharpSub26_48_2_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] ![16, 48, 48, 48] sharpSub26_48_2 := by
  change (![0, 32, 32, 32] : IV) (0 : I) ≤ 8 ∧ 8 ≤ (![16, 48, 48, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 48, 48, 48] (0 : I) 8) sharpLeaf26_104 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (0 : I) 8) ![16, 48, 48, 48] sharpLeaf26_103
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 48, 48] : IV) (0 : I) 8 = ![8, 48, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_104_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (0 : I) 8 = ![8, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_103_ok

def sharpLeaf26_102 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_102_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 48] ![16, 48, 48, 64] sharpLeaf26_102 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 32, 48] ![16, 48, 48, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_48_4 : GridTree := .split 3 48 sharpSub26_48_2 sharpLeaf26_102
theorem sharpSub26_48_4_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] ![16, 48, 48, 64] sharpSub26_48_4 := by
  change (![0, 32, 32, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 48, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 48, 48, 64] (3 : I) 48) sharpSub26_48_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (3 : I) 48) ![16, 48, 48, 64] sharpLeaf26_102
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 48, 64] : IV) (3 : I) 48 = ![16, 48, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_48_2_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (3 : I) 48 = ![0, 32, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_102_ok

def sharpLeaf26_101 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_101_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 48, 32] ![16, 48, 64, 64] sharpLeaf26_101 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 48, 32] ![16, 48, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_48_6 : GridTree := .split 2 48 sharpSub26_48_4 sharpLeaf26_101
theorem sharpSub26_48_6_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] ![16, 48, 64, 64] sharpSub26_48_6 := by
  change (![0, 32, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 48, 64, 64] (2 : I) 48) sharpSub26_48_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (2 : I) 48) ![16, 48, 64, 64] sharpLeaf26_101
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 64, 64] : IV) (2 : I) 48 = ![16, 48, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_48_4_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (2 : I) 48 = ![0, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_101_ok

def sharpLeaf26_100 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_100_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 32, 32] ![16, 64, 64, 64] sharpLeaf26_100 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 48, 32, 32] ![16, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_48_8 : GridTree := .split 1 48 sharpSub26_48_6 sharpLeaf26_100
theorem sharpSub26_48_8_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] ![16, 64, 64, 64] sharpSub26_48_8 := by
  change (![0, 32, 32, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 64, 64, 64] (1 : I) 48) sharpSub26_48_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (1 : I) 48) ![16, 64, 64, 64] sharpLeaf26_100
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 64, 64] : IV) (1 : I) 48 = ![16, 48, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_48_6_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (1 : I) 48 = ![0, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_100_ok

def sharpLeaf26_99 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_99_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 32] ![32, 64, 64, 64] sharpLeaf26_99 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 32, 32] ![32, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_48_10 : GridTree := .split 0 16 sharpSub26_48_8 sharpLeaf26_99
theorem sharpSub26_48_10_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] ![32, 64, 64, 64] sharpSub26_48_10 := by
  change (![0, 32, 32, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![32, 64, 64, 64] (0 : I) 16) sharpSub26_48_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (0 : I) 16) ![32, 64, 64, 64] sharpLeaf26_99
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (0 : I) 16 = ![16, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_48_8_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (0 : I) 16 = ![16, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_99_ok

end MathProofs.ConcaveCoverage.Box
