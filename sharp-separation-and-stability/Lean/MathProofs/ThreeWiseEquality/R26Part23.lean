import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_141 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_141_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 16] ![24, 40, 24, 32] isoLeaf26_141 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 16, 16] ![24, 40, 24, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_140 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_140_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 24, 16] ![24, 40, 32, 24] isoLeaf26_140 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 24, 16] ![24, 40, 32, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_139 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_139_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 24, 24] ![20, 40, 32, 32] isoLeaf26_139 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 24, 24] ![20, 40, 32, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_138 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_138_ok : tree7 strictRay26 (1 : ℤ) ![20, 32, 24, 24] ![24, 40, 32, 32] isoLeaf26_138 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 32, 24, 24] ![24, 40, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_23_4 : GridTree := .split 0 20 isoLeaf26_139 isoLeaf26_138
theorem isoSub26_23_4_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 24, 24] ![24, 40, 32, 32] isoSub26_23_4 := by
  change (![16, 32, 24, 24] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 40, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 24, 24] (Function.update ![24, 40, 32, 32] (0 : I) 20) isoLeaf26_139 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 24, 24] (0 : I) 20) ![24, 40, 32, 32] isoLeaf26_138
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 32, 32] : IV) (0 : I) 20 = ![20, 40, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_139_ok
  · have eq : Function.update (![16, 32, 24, 24] : IV) (0 : I) 20 = ![20, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_138_ok

def isoSub26_23_5 : GridTree := .split 3 24 isoLeaf26_140 isoSub26_23_4
theorem isoSub26_23_5_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 24, 16] ![24, 40, 32, 32] isoSub26_23_5 := by
  change (![16, 32, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 40, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 24, 16] (Function.update ![24, 40, 32, 32] (3 : I) 24) isoLeaf26_140 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 24, 16] (3 : I) 24) ![24, 40, 32, 32] isoSub26_23_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 32, 32] : IV) (3 : I) 24 = ![24, 40, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_140_ok
  · have eq : Function.update (![16, 32, 24, 16] : IV) (3 : I) 24 = ![16, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_4_ok

def isoSub26_23_6 : GridTree := .split 2 24 isoLeaf26_141 isoSub26_23_5
theorem isoSub26_23_6_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 16] ![24, 40, 32, 32] isoSub26_23_6 := by
  change (![16, 32, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 40, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 16] (Function.update ![24, 40, 32, 32] (2 : I) 24) isoLeaf26_141 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 16] (2 : I) 24) ![24, 40, 32, 32] isoSub26_23_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 32, 32] : IV) (2 : I) 24 = ![24, 40, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_141_ok
  · have eq : Function.update (![16, 32, 16, 16] : IV) (2 : I) 24 = ![16, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_5_ok

def isoLeaf26_137 : GridTree := .leaf (some (10 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_137_ok : tree7 strictRay26 (1 : ℤ) ![16, 40, 16, 16] ![24, 48, 24, 32] isoLeaf26_137 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 40, 16, 16] ![24, 48, 24, 32] (some (10 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoLeaf26_136 : GridTree := .leaf (some (9 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_136_ok : tree7 strictRay26 (1 : ℤ) ![16, 40, 24, 16] ![24, 48, 32, 24] isoLeaf26_136 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 40, 24, 16] ![24, 48, 32, 24] (some (9 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoLeaf26_135 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_135_ok : tree7 strictRay26 (1 : ℤ) ![16, 40, 24, 24] ![24, 48, 32, 32] isoLeaf26_135 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 40, 24, 24] ![24, 48, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_23_10 : GridTree := .split 3 24 isoLeaf26_136 isoLeaf26_135
theorem isoSub26_23_10_ok : tree7 strictRay26 (1 : ℤ) ![16, 40, 24, 16] ![24, 48, 32, 32] isoSub26_23_10 := by
  change (![16, 40, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 48, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 40, 24, 16] (Function.update ![24, 48, 32, 32] (3 : I) 24) isoLeaf26_136 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 40, 24, 16] (3 : I) 24) ![24, 48, 32, 32] isoLeaf26_135
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 32, 32] : IV) (3 : I) 24 = ![24, 48, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_136_ok
  · have eq : Function.update (![16, 40, 24, 16] : IV) (3 : I) 24 = ![16, 40, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_135_ok

def isoSub26_23_11 : GridTree := .split 2 24 isoLeaf26_137 isoSub26_23_10
theorem isoSub26_23_11_ok : tree7 strictRay26 (1 : ℤ) ![16, 40, 16, 16] ![24, 48, 32, 32] isoSub26_23_11 := by
  change (![16, 40, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 48, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 40, 16, 16] (Function.update ![24, 48, 32, 32] (2 : I) 24) isoLeaf26_137 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 40, 16, 16] (2 : I) 24) ![24, 48, 32, 32] isoSub26_23_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 32, 32] : IV) (2 : I) 24 = ![24, 48, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_137_ok
  · have eq : Function.update (![16, 40, 16, 16] : IV) (2 : I) 24 = ![16, 40, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_10_ok

def isoSub26_23_12 : GridTree := .split 1 40 isoSub26_23_6 isoSub26_23_11
theorem isoSub26_23_12_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 16] ![24, 48, 32, 32] isoSub26_23_12 := by
  change (![16, 32, 16, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![24, 48, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 16] (Function.update ![24, 48, 32, 32] (1 : I) 40) isoSub26_23_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 16] (1 : I) 40) ![24, 48, 32, 32] isoSub26_23_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 32, 32] : IV) (1 : I) 40 = ![24, 40, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_6_ok
  · have eq : Function.update (![16, 32, 16, 16] : IV) (1 : I) 40 = ![16, 40, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_11_ok

def isoLeaf26_134 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_134_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] ![28, 36, 24, 24] isoLeaf26_134 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] ![28, 36, 24, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_133 : GridTree := .leaf (some (15 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_133_ok : tree7 strictRay26 (1 : ℤ) ![24, 36, 16, 16] ![28, 40, 24, 24] isoLeaf26_133 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 36, 16, 16] ![28, 40, 24, 24] (some (15 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_23_15 : GridTree := .split 1 36 isoLeaf26_134 isoLeaf26_133
theorem isoSub26_23_15_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] ![28, 40, 24, 24] isoSub26_23_15 := by
  change (![24, 32, 16, 16] : IV) (1 : I) ≤ 36 ∧ 36 ≤ (![28, 40, 24, 24] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![28, 40, 24, 24] (1 : I) 36) isoLeaf26_134 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (1 : I) 36) ![28, 40, 24, 24] isoLeaf26_133
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 40, 24, 24] : IV) (1 : I) 36 = ![28, 36, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_134_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (1 : I) 36 = ![24, 36, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_133_ok

def isoLeaf26_132 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_132_ok : tree7 strictRay26 (1 : ℤ) ![28, 32, 16, 16] ![32, 40, 24, 24] isoLeaf26_132 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 32, 16, 16] ![32, 40, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_23_17 : GridTree := .split 0 28 isoSub26_23_15 isoLeaf26_132
theorem isoSub26_23_17_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] ![32, 40, 24, 24] isoSub26_23_17 := by
  change (![24, 32, 16, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 24, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![32, 40, 24, 24] (0 : I) 28) isoSub26_23_15 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (0 : I) 28) ![32, 40, 24, 24] isoLeaf26_132
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 24, 24] : IV) (0 : I) 28 = ![28, 40, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_15_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (0 : I) 28 = ![28, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_132_ok

def isoLeaf26_131 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_131_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 24] ![32, 40, 24, 32] isoLeaf26_131 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 16, 24] ![32, 40, 24, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_23_19 : GridTree := .split 3 24 isoSub26_23_17 isoLeaf26_131
theorem isoSub26_23_19_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] ![32, 40, 24, 32] isoSub26_23_19 := by
  change (![24, 32, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 24, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![32, 40, 24, 32] (3 : I) 24) isoSub26_23_17 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (3 : I) 24) ![32, 40, 24, 32] isoLeaf26_131
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 24, 32] : IV) (3 : I) 24 = ![32, 40, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_17_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (3 : I) 24 = ![24, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_131_ok

def isoLeaf26_130 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_130_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 24, 16] ![32, 40, 32, 32] isoLeaf26_130 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 24, 16] ![32, 40, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_23_21 : GridTree := .split 2 24 isoSub26_23_19 isoLeaf26_130
theorem isoSub26_23_21_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] ![32, 40, 32, 32] isoSub26_23_21 := by
  change (![24, 32, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![32, 40, 32, 32] (2 : I) 24) isoSub26_23_19 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (2 : I) 24) ![32, 40, 32, 32] isoLeaf26_130
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 32] : IV) (2 : I) 24 = ![32, 40, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_19_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (2 : I) 24 = ![24, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_130_ok

def isoLeaf26_129 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_129_ok : tree7 strictRay26 (1 : ℤ) ![24, 40, 16, 16] ![32, 48, 32, 32] isoLeaf26_129 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 40, 16, 16] ![32, 48, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_23_23 : GridTree := .split 1 40 isoSub26_23_21 isoLeaf26_129
theorem isoSub26_23_23_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] ![32, 48, 32, 32] isoSub26_23_23 := by
  change (![24, 32, 16, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![32, 48, 32, 32] (1 : I) 40) isoSub26_23_21 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (1 : I) 40) ![32, 48, 32, 32] isoLeaf26_129
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 32] : IV) (1 : I) 40 = ![32, 40, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_21_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (1 : I) 40 = ![24, 40, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_129_ok

def isoSub26_23_24 : GridTree := .split 0 24 isoSub26_23_12 isoSub26_23_23
theorem isoSub26_23_24_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 16] ![32, 48, 32, 32] isoSub26_23_24 := by
  change (![16, 32, 16, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 16] (Function.update ![32, 48, 32, 32] (0 : I) 24) isoSub26_23_12 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 16] (0 : I) 24) ![32, 48, 32, 32] isoSub26_23_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 32] : IV) (0 : I) 24 = ![24, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_12_ok
  · have eq : Function.update (![16, 32, 16, 16] : IV) (0 : I) 24 = ![24, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_23_ok

end MathProofs.ConcaveCoverage.Box
