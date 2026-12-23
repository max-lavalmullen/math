import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_105 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_105_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] ![24, 48, 48, 16] isoLeaf26_105 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] ![24, 48, 48, 16] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_104 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_104_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 40, 40, 8] isoLeaf26_104 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 40, 40, 8] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoLeaf26_103 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_103_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 8] ![32, 40, 40, 16] isoLeaf26_103 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 32, 8] ![32, 40, 40, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_3 : GridTree := .split 3 8 isoLeaf26_104 isoLeaf26_103
theorem isoSub26_28_3_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 40, 40, 16] isoSub26_28_3 := by
  change (![24, 32, 32, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 40, 16] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 0] (Function.update ![32, 40, 40, 16] (3 : I) 8) isoLeaf26_104 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 32, 0] (3 : I) 8) ![32, 40, 40, 16] isoLeaf26_103
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 40, 16] : IV) (3 : I) 8 = ![32, 40, 40, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_104_ok
  · have eq : Function.update (![24, 32, 32, 0] : IV) (3 : I) 8 = ![24, 32, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_103_ok

def isoLeaf26_102 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_102_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 40, 0] ![32, 40, 48, 16] isoLeaf26_102 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 40, 0] ![32, 40, 48, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_28_5 : GridTree := .split 2 40 isoSub26_28_3 isoLeaf26_102
theorem isoSub26_28_5_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 40, 48, 16] isoSub26_28_5 := by
  change (![24, 32, 32, 0] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 40, 48, 16] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 0] (Function.update ![32, 40, 48, 16] (2 : I) 40) isoSub26_28_3 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 32, 0] (2 : I) 40) ![32, 40, 48, 16] isoLeaf26_102
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 48, 16] : IV) (2 : I) 40 = ![32, 40, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_3_ok
  · have eq : Function.update (![24, 32, 32, 0] : IV) (2 : I) 40 = ![24, 32, 40, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_102_ok

def isoLeaf26_101 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_101_ok : tree7 strictRay26 (1 : ℤ) ![24, 40, 32, 0] ![32, 48, 48, 16] isoLeaf26_101 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 40, 32, 0] ![32, 48, 48, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_7 : GridTree := .split 1 40 isoSub26_28_5 isoLeaf26_101
theorem isoSub26_28_7_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 48, 48, 16] isoSub26_28_7 := by
  change (![24, 32, 32, 0] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 48, 16] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 0] (Function.update ![32, 48, 48, 16] (1 : I) 40) isoSub26_28_5 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 32, 0] (1 : I) 40) ![32, 48, 48, 16] isoLeaf26_101
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 48, 16] : IV) (1 : I) 40 = ![32, 40, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_5_ok
  · have eq : Function.update (![24, 32, 32, 0] : IV) (1 : I) 40 = ![24, 40, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_101_ok

def isoSub26_28_8 : GridTree := .split 0 24 isoLeaf26_105 isoSub26_28_7
theorem isoSub26_28_8_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 48, 16] isoSub26_28_8 := by
  change (![16, 32, 32, 0] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 48, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 48, 48, 16] (0 : I) 24) isoLeaf26_105 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (0 : I) 24) ![32, 48, 48, 16] isoSub26_28_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 48, 16] : IV) (0 : I) 24 = ![24, 48, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_105_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (0 : I) 24 = ![24, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_7_ok

def isoLeaf26_100 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_100_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] ![20, 40, 40, 24] isoLeaf26_100 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] ![20, 40, 40, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_99 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_99_ok : tree7 strictRay26 (1 : ℤ) ![20, 32, 32, 16] ![24, 40, 40, 24] isoLeaf26_99 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 32, 32, 16] ![24, 40, 40, 24] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_11 : GridTree := .split 0 20 isoLeaf26_100 isoLeaf26_99
theorem isoSub26_28_11_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] ![24, 40, 40, 24] isoSub26_28_11 := by
  change (![16, 32, 32, 16] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 40, 40, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![24, 40, 40, 24] (0 : I) 20) isoLeaf26_100 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (0 : I) 20) ![24, 40, 40, 24] isoLeaf26_99
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 40, 24] : IV) (0 : I) 20 = ![20, 40, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_100_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (0 : I) 20 = ![20, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_99_ok

def isoLeaf26_98 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_98_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 24] ![24, 40, 40, 32] isoLeaf26_98 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 32, 24] ![24, 40, 40, 32] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_13 : GridTree := .split 3 24 isoSub26_28_11 isoLeaf26_98
theorem isoSub26_28_13_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] ![24, 40, 40, 32] isoSub26_28_13 := by
  change (![16, 32, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 40, 40, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![24, 40, 40, 32] (3 : I) 24) isoSub26_28_11 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (3 : I) 24) ![24, 40, 40, 32] isoLeaf26_98
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 40, 32] : IV) (3 : I) 24 = ![24, 40, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_11_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (3 : I) 24 = ![16, 32, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_98_ok

def isoLeaf26_97 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_97_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 40, 16] ![24, 40, 48, 32] isoLeaf26_97 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 40, 16] ![24, 40, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_15 : GridTree := .split 2 40 isoSub26_28_13 isoLeaf26_97
theorem isoSub26_28_15_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] ![24, 40, 48, 32] isoSub26_28_15 := by
  change (![16, 32, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 40, 48, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![24, 40, 48, 32] (2 : I) 40) isoSub26_28_13 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (2 : I) 40) ![24, 40, 48, 32] isoLeaf26_97
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 48, 32] : IV) (2 : I) 40 = ![24, 40, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_13_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (2 : I) 40 = ![16, 32, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_97_ok

def isoLeaf26_96 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_96_ok : tree7 strictRay26 (1 : ℤ) ![16, 40, 32, 16] ![24, 48, 48, 32] isoLeaf26_96 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 40, 32, 16] ![24, 48, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_17 : GridTree := .split 1 40 isoSub26_28_15 isoLeaf26_96
theorem isoSub26_28_17_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] ![24, 48, 48, 32] isoSub26_28_17 := by
  change (![16, 32, 32, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![24, 48, 48, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![24, 48, 48, 32] (1 : I) 40) isoSub26_28_15 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (1 : I) 40) ![24, 48, 48, 32] isoLeaf26_96
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 48, 32] : IV) (1 : I) 40 = ![24, 40, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_15_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (1 : I) 40 = ![16, 40, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_96_ok

def isoLeaf26_95 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_95_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 32, 16] ![32, 48, 48, 32] isoLeaf26_95 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 32, 16] ![32, 48, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_19 : GridTree := .split 0 24 isoSub26_28_17 isoLeaf26_95
theorem isoSub26_28_19_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] ![32, 48, 48, 32] isoSub26_28_19 := by
  change (![16, 32, 32, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 48, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![32, 48, 48, 32] (0 : I) 24) isoSub26_28_17 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (0 : I) 24) ![32, 48, 48, 32] isoLeaf26_95
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 48, 32] : IV) (0 : I) 24 = ![24, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_17_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (0 : I) 24 = ![24, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_95_ok

def isoSub26_28_20 : GridTree := .split 3 16 isoSub26_28_8 isoSub26_28_19
theorem isoSub26_28_20_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 48, 32] isoSub26_28_20 := by
  change (![16, 32, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 48, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 48, 48, 32] (3 : I) 16) isoSub26_28_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (3 : I) 16) ![32, 48, 48, 32] isoSub26_28_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 48, 32] : IV) (3 : I) 16 = ![32, 48, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_8_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (3 : I) 16 = ![16, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_19_ok

def isoLeaf26_94 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_94_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 48, 0] ![32, 48, 64, 32] isoLeaf26_94 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 48, 0] ![32, 48, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_22 : GridTree := .split 2 48 isoSub26_28_20 isoLeaf26_94
theorem isoSub26_28_22_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 64, 32] isoSub26_28_22 := by
  change (![16, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 48, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 48, 64, 32] (2 : I) 48) isoSub26_28_20 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (2 : I) 48) ![32, 48, 64, 32] isoLeaf26_94
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 64, 32] : IV) (2 : I) 48 = ![32, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_20_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (2 : I) 48 = ![16, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_94_ok

def isoLeaf26_93 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_93_ok : tree7 strictRay26 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] isoLeaf26_93 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_28_24 : GridTree := .split 1 48 isoSub26_28_22 isoLeaf26_93
theorem isoSub26_28_24_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] ![32, 64, 64, 32] isoSub26_28_24 := by
  change (![16, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 64, 64, 32] (1 : I) 48) isoSub26_28_22 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (1 : I) 48) ![32, 64, 64, 32] isoLeaf26_93
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (1 : I) 48 = ![32, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_22_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (1 : I) 48 = ![16, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_93_ok

end MathProofs.ConcaveCoverage.Box
