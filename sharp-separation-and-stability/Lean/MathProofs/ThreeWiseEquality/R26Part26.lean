import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_122 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_122_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] ![24, 48, 16, 48] isoLeaf26_122 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] ![24, 48, 16, 48] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_121 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_121_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 32] ![32, 40, 8, 48] isoLeaf26_121 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 0, 32] ![32, 40, 8, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf26_120 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_120_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 8, 32] ![32, 40, 16, 48] isoLeaf26_120 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 8, 32] ![32, 40, 16, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_3 : GridTree := .split 2 8 isoLeaf26_121 isoLeaf26_120
theorem isoSub26_26_3_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 32] ![32, 40, 16, 48] isoSub26_26_3 := by
  change (![24, 32, 0, 32] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 16, 48] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 32] (Function.update ![32, 40, 16, 48] (2 : I) 8) isoLeaf26_121 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 0, 32] (2 : I) 8) ![32, 40, 16, 48] isoLeaf26_120
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 48] : IV) (2 : I) 8 = ![32, 40, 8, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_121_ok
  · have eq : Function.update (![24, 32, 0, 32] : IV) (2 : I) 8 = ![24, 32, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_120_ok

def isoLeaf26_119 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_119_ok : tree7 strictRay26 (1 : ℤ) ![24, 40, 0, 32] ![32, 48, 16, 48] isoLeaf26_119 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 40, 0, 32] ![32, 48, 16, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_5 : GridTree := .split 1 40 isoSub26_26_3 isoLeaf26_119
theorem isoSub26_26_5_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 32] ![32, 48, 16, 48] isoSub26_26_5 := by
  change (![24, 32, 0, 32] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 16, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 32] (Function.update ![32, 48, 16, 48] (1 : I) 40) isoSub26_26_3 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 0, 32] (1 : I) 40) ![32, 48, 16, 48] isoLeaf26_119
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 48] : IV) (1 : I) 40 = ![32, 40, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_3_ok
  · have eq : Function.update (![24, 32, 0, 32] : IV) (1 : I) 40 = ![24, 40, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_119_ok

def isoSub26_26_6 : GridTree := .split 0 24 isoLeaf26_122 isoSub26_26_5
theorem isoSub26_26_6_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 16, 48] isoSub26_26_6 := by
  change (![16, 32, 0, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 16, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 48, 16, 48] (0 : I) 24) isoLeaf26_122 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (0 : I) 24) ![32, 48, 16, 48] isoSub26_26_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 48] : IV) (0 : I) 24 = ![24, 48, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_122_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (0 : I) 24 = ![24, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_5_ok

def isoLeaf26_118 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_118_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 48] ![32, 48, 16, 64] isoLeaf26_118 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 0, 48] ![32, 48, 16, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_26_8 : GridTree := .split 3 48 isoSub26_26_6 isoLeaf26_118
theorem isoSub26_26_8_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 16, 64] isoSub26_26_8 := by
  change (![16, 32, 0, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 48, 16, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 48, 16, 64] (3 : I) 48) isoSub26_26_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (3 : I) 48) ![32, 48, 16, 64] isoLeaf26_118
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 64] : IV) (3 : I) 48 = ![32, 48, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_6_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (3 : I) 48 = ![16, 32, 0, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_118_ok

def isoLeaf26_117 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_117_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] ![20, 40, 24, 40] isoLeaf26_117 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] ![20, 40, 24, 40] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_116 : GridTree := .leaf (some (10 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_116_ok : tree7 strictRay26 (1 : ℤ) ![20, 32, 16, 32] ![24, 40, 24, 40] isoLeaf26_116 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 32, 16, 32] ![24, 40, 24, 40] (some (10 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_11 : GridTree := .split 0 20 isoLeaf26_117 isoLeaf26_116
theorem isoSub26_26_11_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] ![24, 40, 24, 40] isoSub26_26_11 := by
  change (![16, 32, 16, 32] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 40, 24, 40] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![24, 40, 24, 40] (0 : I) 20) isoLeaf26_117 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (0 : I) 20) ![24, 40, 24, 40] isoLeaf26_116
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 24, 40] : IV) (0 : I) 20 = ![20, 40, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_117_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (0 : I) 20 = ![20, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_116_ok

def isoLeaf26_115 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_115_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 40] ![24, 40, 24, 48] isoLeaf26_115 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 16, 40] ![24, 40, 24, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_13 : GridTree := .split 3 40 isoSub26_26_11 isoLeaf26_115
theorem isoSub26_26_13_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] ![24, 40, 24, 48] isoSub26_26_13 := by
  change (![16, 32, 16, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 40, 24, 48] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![24, 40, 24, 48] (3 : I) 40) isoSub26_26_11 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (3 : I) 40) ![24, 40, 24, 48] isoLeaf26_115
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 24, 48] : IV) (3 : I) 40 = ![24, 40, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_11_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (3 : I) 40 = ![16, 32, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_115_ok

def isoLeaf26_114 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_114_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 24, 32] ![24, 40, 32, 48] isoLeaf26_114 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 24, 32] ![24, 40, 32, 48] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_15 : GridTree := .split 2 24 isoSub26_26_13 isoLeaf26_114
theorem isoSub26_26_15_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] ![24, 40, 32, 48] isoSub26_26_15 := by
  change (![16, 32, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 40, 32, 48] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![24, 40, 32, 48] (2 : I) 24) isoSub26_26_13 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (2 : I) 24) ![24, 40, 32, 48] isoLeaf26_114
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 32, 48] : IV) (2 : I) 24 = ![24, 40, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_13_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (2 : I) 24 = ![16, 32, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_114_ok

def isoLeaf26_113 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_113_ok : tree7 strictRay26 (1 : ℤ) ![16, 40, 16, 32] ![24, 48, 32, 48] isoLeaf26_113 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 40, 16, 32] ![24, 48, 32, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_17 : GridTree := .split 1 40 isoSub26_26_15 isoLeaf26_113
theorem isoSub26_26_17_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] ![24, 48, 32, 48] isoSub26_26_17 := by
  change (![16, 32, 16, 32] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![24, 48, 32, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![24, 48, 32, 48] (1 : I) 40) isoSub26_26_15 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (1 : I) 40) ![24, 48, 32, 48] isoLeaf26_113
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 32, 48] : IV) (1 : I) 40 = ![24, 40, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_15_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (1 : I) 40 = ![16, 40, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_113_ok

def isoLeaf26_112 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_112_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 32] ![32, 48, 32, 48] isoLeaf26_112 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 16, 32] ![32, 48, 32, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_19 : GridTree := .split 0 24 isoSub26_26_17 isoLeaf26_112
theorem isoSub26_26_19_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] ![32, 48, 32, 48] isoSub26_26_19 := by
  change (![16, 32, 16, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 32, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![32, 48, 32, 48] (0 : I) 24) isoSub26_26_17 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (0 : I) 24) ![32, 48, 32, 48] isoLeaf26_112
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 48] : IV) (0 : I) 24 = ![24, 48, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_17_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (0 : I) 24 = ![24, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_112_ok

def isoLeaf26_111 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_111_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 48] ![32, 48, 32, 64] isoLeaf26_111 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 16, 48] ![32, 48, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_21 : GridTree := .split 3 48 isoSub26_26_19 isoLeaf26_111
theorem isoSub26_26_21_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] ![32, 48, 32, 64] isoSub26_26_21 := by
  change (![16, 32, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 48, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 32] (Function.update ![32, 48, 32, 64] (3 : I) 48) isoSub26_26_19 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 32] (3 : I) 48) ![32, 48, 32, 64] isoLeaf26_111
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 64] : IV) (3 : I) 48 = ![32, 48, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_19_ok
  · have eq : Function.update (![16, 32, 16, 32] : IV) (3 : I) 48 = ![16, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_111_ok

def isoSub26_26_22 : GridTree := .split 2 16 isoSub26_26_8 isoSub26_26_21
theorem isoSub26_26_22_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 32, 64] isoSub26_26_22 := by
  change (![16, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 48, 32, 64] (2 : I) 16) isoSub26_26_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (2 : I) 16) ![32, 48, 32, 64] isoSub26_26_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 64] : IV) (2 : I) 16 = ![32, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_8_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (2 : I) 16 = ![16, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_21_ok

def isoLeaf26_110 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_110_ok : tree7 strictRay26 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] isoLeaf26_110 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_26_24 : GridTree := .split 1 48 isoSub26_26_22 isoLeaf26_110
theorem isoSub26_26_24_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] ![32, 64, 32, 64] isoSub26_26_24 := by
  change (![16, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 64, 32, 64] (1 : I) 48) isoSub26_26_22 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 0, 32] (1 : I) 48) ![32, 64, 32, 64] isoLeaf26_110
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (1 : I) 48 = ![32, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_22_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (1 : I) 48 = ![16, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_110_ok

end MathProofs.ConcaveCoverage.Box
