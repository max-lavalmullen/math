import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_136 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_136_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] ![24, 40, 16, 48] sharpLeaf26_136 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] ![24, 40, 16, 48] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_135 : GridTree := .leaf (some (10 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_135_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 0, 32] ![24, 48, 16, 48] sharpLeaf26_135 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 40, 0, 32] ![24, 48, 16, 48] (some (10 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_45_2 : GridTree := .split 1 40 sharpLeaf26_136 sharpLeaf26_135
theorem sharpSub26_45_2_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] ![24, 48, 16, 48] sharpSub26_45_2 := by
  change (![16, 32, 0, 32] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![24, 48, 16, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![24, 48, 16, 48] (1 : I) 40) sharpLeaf26_136 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (1 : I) 40) ![24, 48, 16, 48] sharpLeaf26_135
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 16, 48] : IV) (1 : I) 40 = ![24, 40, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_136_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (1 : I) 40 = ![16, 40, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_135_ok

def sharpLeaf26_134 : GridTree := .leaf (some (10 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_134_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 32] ![32, 40, 8, 48] sharpLeaf26_134 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 0, 32] ![32, 40, 8, 48] (some (10 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_133 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_133_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 8, 32] ![32, 40, 16, 48] sharpLeaf26_133 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 8, 32] ![32, 40, 16, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_5 : GridTree := .split 2 8 sharpLeaf26_134 sharpLeaf26_133
theorem sharpSub26_45_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 32] ![32, 40, 16, 48] sharpSub26_45_5 := by
  change (![24, 32, 0, 32] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 16, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 32] (Function.update ![32, 40, 16, 48] (2 : I) 8) sharpLeaf26_134 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 0, 32] (2 : I) 8) ![32, 40, 16, 48] sharpLeaf26_133
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 48] : IV) (2 : I) 8 = ![32, 40, 8, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_134_ok
  · have eq : Function.update (![24, 32, 0, 32] : IV) (2 : I) 8 = ![24, 32, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_133_ok

def sharpLeaf26_132 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_132_ok : tree19 sharpRay26 (1 : ℤ) ![24, 40, 0, 32] ![32, 48, 16, 48] sharpLeaf26_132 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 40, 0, 32] ![32, 48, 16, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_7 : GridTree := .split 1 40 sharpSub26_45_5 sharpLeaf26_132
theorem sharpSub26_45_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 32] ![32, 48, 16, 48] sharpSub26_45_7 := by
  change (![24, 32, 0, 32] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 16, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 0, 32] (Function.update ![32, 48, 16, 48] (1 : I) 40) sharpSub26_45_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 0, 32] (1 : I) 40) ![32, 48, 16, 48] sharpLeaf26_132
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 48] : IV) (1 : I) 40 = ![32, 40, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_5_ok
  · have eq : Function.update (![24, 32, 0, 32] : IV) (1 : I) 40 = ![24, 40, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_132_ok

def sharpSub26_45_8 : GridTree := .split 0 24 sharpSub26_45_2 sharpSub26_45_7
theorem sharpSub26_45_8_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 16, 48] sharpSub26_45_8 := by
  change (![16, 32, 0, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 16, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 48, 16, 48] (0 : I) 24) sharpSub26_45_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (0 : I) 24) ![32, 48, 16, 48] sharpSub26_45_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 48] : IV) (0 : I) 24 = ![24, 48, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_2_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (0 : I) 24 = ![24, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_7_ok

def sharpLeaf26_131 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_131_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 48] ![32, 48, 16, 64] sharpLeaf26_131 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 0, 48] ![32, 48, 16, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_45_10 : GridTree := .split 3 48 sharpSub26_45_8 sharpLeaf26_131
theorem sharpSub26_45_10_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 16, 64] sharpSub26_45_10 := by
  change (![16, 32, 0, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 48, 16, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 48, 16, 64] (3 : I) 48) sharpSub26_45_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (3 : I) 48) ![32, 48, 16, 64] sharpLeaf26_131
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 64] : IV) (3 : I) 48 = ![32, 48, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_8_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (3 : I) 48 = ![16, 32, 0, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_131_ok

def sharpLeaf26_130 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_130_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] ![20, 40, 24, 40] sharpLeaf26_130 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] ![20, 40, 24, 40] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_129 : GridTree := .leaf (some (10 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_129_ok : tree19 sharpRay26 (1 : ℤ) ![20, 32, 16, 32] ![24, 40, 24, 40] sharpLeaf26_129 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 32, 16, 32] ![24, 40, 24, 40] (some (10 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_13 : GridTree := .split 0 20 sharpLeaf26_130 sharpLeaf26_129
theorem sharpSub26_45_13_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] ![24, 40, 24, 40] sharpSub26_45_13 := by
  change (![16, 32, 16, 32] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 40, 24, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![24, 40, 24, 40] (0 : I) 20) sharpLeaf26_130 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (0 : I) 20) ![24, 40, 24, 40] sharpLeaf26_129
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 24, 40] : IV) (0 : I) 20 = ![20, 40, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_130_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (0 : I) 20 = ![20, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_129_ok

def sharpLeaf26_128 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_128_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 40] ![24, 40, 24, 48] sharpLeaf26_128 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 16, 40] ![24, 40, 24, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_15 : GridTree := .split 3 40 sharpSub26_45_13 sharpLeaf26_128
theorem sharpSub26_45_15_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] ![24, 40, 24, 48] sharpSub26_45_15 := by
  change (![16, 32, 16, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 40, 24, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![24, 40, 24, 48] (3 : I) 40) sharpSub26_45_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (3 : I) 40) ![24, 40, 24, 48] sharpLeaf26_128
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 24, 48] : IV) (3 : I) 40 = ![24, 40, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_13_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (3 : I) 40 = ![16, 32, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_128_ok

def sharpLeaf26_127 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_127_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 24, 32] ![24, 40, 32, 48] sharpLeaf26_127 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 24, 32] ![24, 40, 32, 48] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_17 : GridTree := .split 2 24 sharpSub26_45_15 sharpLeaf26_127
theorem sharpSub26_45_17_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] ![24, 40, 32, 48] sharpSub26_45_17 := by
  change (![16, 32, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 40, 32, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![24, 40, 32, 48] (2 : I) 24) sharpSub26_45_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (2 : I) 24) ![24, 40, 32, 48] sharpLeaf26_127
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 32, 48] : IV) (2 : I) 24 = ![24, 40, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_15_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (2 : I) 24 = ![16, 32, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_127_ok

def sharpLeaf26_126 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_126_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 16, 32] ![24, 48, 32, 48] sharpLeaf26_126 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 40, 16, 32] ![24, 48, 32, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_19 : GridTree := .split 1 40 sharpSub26_45_17 sharpLeaf26_126
theorem sharpSub26_45_19_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] ![24, 48, 32, 48] sharpSub26_45_19 := by
  change (![16, 32, 16, 32] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![24, 48, 32, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![24, 48, 32, 48] (1 : I) 40) sharpSub26_45_17 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (1 : I) 40) ![24, 48, 32, 48] sharpLeaf26_126
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 32, 48] : IV) (1 : I) 40 = ![24, 40, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_17_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (1 : I) 40 = ![16, 40, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_126_ok

def sharpLeaf26_125 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_125_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 32] ![32, 48, 32, 48] sharpLeaf26_125 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 16, 32] ![32, 48, 32, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_21 : GridTree := .split 0 24 sharpSub26_45_19 sharpLeaf26_125
theorem sharpSub26_45_21_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] ![32, 48, 32, 48] sharpSub26_45_21 := by
  change (![16, 32, 16, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 32, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![32, 48, 32, 48] (0 : I) 24) sharpSub26_45_19 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (0 : I) 24) ![32, 48, 32, 48] sharpLeaf26_125
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 48] : IV) (0 : I) 24 = ![24, 48, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_19_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (0 : I) 24 = ![24, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_125_ok

def sharpLeaf26_124 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_124_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 48] ![32, 48, 32, 64] sharpLeaf26_124 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 16, 48] ![32, 48, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_23 : GridTree := .split 3 48 sharpSub26_45_21 sharpLeaf26_124
theorem sharpSub26_45_23_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] ![32, 48, 32, 64] sharpSub26_45_23 := by
  change (![16, 32, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 48, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![32, 48, 32, 64] (3 : I) 48) sharpSub26_45_21 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (3 : I) 48) ![32, 48, 32, 64] sharpLeaf26_124
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 64] : IV) (3 : I) 48 = ![32, 48, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_21_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (3 : I) 48 = ![16, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_124_ok

def sharpSub26_45_24 : GridTree := .split 2 16 sharpSub26_45_10 sharpSub26_45_23
theorem sharpSub26_45_24_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 32, 64] sharpSub26_45_24 := by
  change (![16, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 48, 32, 64] (2 : I) 16) sharpSub26_45_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (2 : I) 16) ![32, 48, 32, 64] sharpSub26_45_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 64] : IV) (2 : I) 16 = ![32, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_10_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (2 : I) 16 = ![16, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_23_ok

def sharpLeaf26_123 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_123_ok : tree19 sharpRay26 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] sharpLeaf26_123 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_45_26 : GridTree := .split 1 48 sharpSub26_45_24 sharpLeaf26_123
theorem sharpSub26_45_26_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] ![32, 64, 32, 64] sharpSub26_45_26 := by
  change (![16, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 64, 32, 64] (1 : I) 48) sharpSub26_45_24 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (1 : I) 48) ![32, 64, 32, 64] sharpLeaf26_123
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (1 : I) 48 = ![32, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_24_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (1 : I) 48 = ![16, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_123_ok

end MathProofs.ConcaveCoverage.Box
