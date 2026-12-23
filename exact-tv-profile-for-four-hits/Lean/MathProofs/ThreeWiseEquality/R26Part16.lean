import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_188 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_188_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 16] ![24, 24, 40, 32] isoLeaf26_188 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 32, 16] ![24, 24, 40, 32] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_187 : GridTree := .leaf (some (12 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_187_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 40, 16] ![24, 24, 48, 32] isoLeaf26_187 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 40, 16] ![24, 24, 48, 32] (some (12 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_16_2 : GridTree := .split 2 40 isoLeaf26_188 isoLeaf26_187
theorem isoSub26_16_2_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 16] ![24, 24, 48, 32] isoSub26_16_2 := by
  change (![16, 16, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 24, 48, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 16] (Function.update ![24, 24, 48, 32] (2 : I) 40) isoLeaf26_188 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 16] (2 : I) 40) ![24, 24, 48, 32] isoLeaf26_187
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 48, 32] : IV) (2 : I) 40 = ![24, 24, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_188_ok
  · have eq : Function.update (![16, 16, 32, 16] : IV) (2 : I) 40 = ![16, 16, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_187_ok

def isoLeaf26_186 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_186_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 16] ![24, 32, 40, 24] isoLeaf26_186 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 32, 16] ![24, 32, 40, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_185 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_185_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 24] ![20, 32, 40, 32] isoLeaf26_185 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 32, 24] ![20, 32, 40, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_184 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_184_ok : tree7 strictRay26 (1 : ℤ) ![20, 24, 32, 24] ![24, 32, 40, 32] isoLeaf26_184 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 24, 32, 24] ![24, 32, 40, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_16_6 : GridTree := .split 0 20 isoLeaf26_185 isoLeaf26_184
theorem isoSub26_16_6_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 24] ![24, 32, 40, 32] isoSub26_16_6 := by
  change (![16, 24, 32, 24] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 32, 40, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 24] (Function.update ![24, 32, 40, 32] (0 : I) 20) isoLeaf26_185 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 32, 24] (0 : I) 20) ![24, 32, 40, 32] isoLeaf26_184
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 40, 32] : IV) (0 : I) 20 = ![20, 32, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_185_ok
  · have eq : Function.update (![16, 24, 32, 24] : IV) (0 : I) 20 = ![20, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_184_ok

def isoSub26_16_7 : GridTree := .split 3 24 isoLeaf26_186 isoSub26_16_6
theorem isoSub26_16_7_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 16] ![24, 32, 40, 32] isoSub26_16_7 := by
  change (![16, 24, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 40, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 16] (Function.update ![24, 32, 40, 32] (3 : I) 24) isoLeaf26_186 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 32, 16] (3 : I) 24) ![24, 32, 40, 32] isoSub26_16_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 40, 32] : IV) (3 : I) 24 = ![24, 32, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_186_ok
  · have eq : Function.update (![16, 24, 32, 16] : IV) (3 : I) 24 = ![16, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_6_ok

def isoLeaf26_183 : GridTree := .leaf (some (9 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_183_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 40, 16] ![24, 32, 48, 24] isoLeaf26_183 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 40, 16] ![24, 32, 48, 24] (some (9 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoLeaf26_182 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_182_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 40, 24] ![24, 32, 48, 32] isoLeaf26_182 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 40, 24] ![24, 32, 48, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_16_10 : GridTree := .split 3 24 isoLeaf26_183 isoLeaf26_182
theorem isoSub26_16_10_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 40, 16] ![24, 32, 48, 32] isoSub26_16_10 := by
  change (![16, 24, 40, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 48, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 40, 16] (Function.update ![24, 32, 48, 32] (3 : I) 24) isoLeaf26_183 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 40, 16] (3 : I) 24) ![24, 32, 48, 32] isoLeaf26_182
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 48, 32] : IV) (3 : I) 24 = ![24, 32, 48, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_183_ok
  · have eq : Function.update (![16, 24, 40, 16] : IV) (3 : I) 24 = ![16, 24, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_182_ok

def isoSub26_16_11 : GridTree := .split 2 40 isoSub26_16_7 isoSub26_16_10
theorem isoSub26_16_11_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 16] ![24, 32, 48, 32] isoSub26_16_11 := by
  change (![16, 24, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 32, 48, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 16] (Function.update ![24, 32, 48, 32] (2 : I) 40) isoSub26_16_7 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 32, 16] (2 : I) 40) ![24, 32, 48, 32] isoSub26_16_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 48, 32] : IV) (2 : I) 40 = ![24, 32, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_7_ok
  · have eq : Function.update (![16, 24, 32, 16] : IV) (2 : I) 40 = ![16, 24, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_10_ok

def isoSub26_16_12 : GridTree := .split 1 24 isoSub26_16_2 isoSub26_16_11
theorem isoSub26_16_12_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 16] ![24, 32, 48, 32] isoSub26_16_12 := by
  change (![16, 16, 32, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 48, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 16] (Function.update ![24, 32, 48, 32] (1 : I) 24) isoSub26_16_2 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 16] (1 : I) 24) ![24, 32, 48, 32] isoSub26_16_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 48, 32] : IV) (1 : I) 24 = ![24, 24, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_2_ok
  · have eq : Function.update (![16, 16, 32, 16] : IV) (1 : I) 24 = ![16, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_11_ok

def isoLeaf26_181 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_181_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] ![28, 20, 40, 24] isoLeaf26_181 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] ![28, 20, 40, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_180 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_180_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 32, 16] ![28, 24, 36, 24] isoLeaf26_180 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 20, 32, 16] ![28, 24, 36, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_179 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_179_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 36, 16] ![28, 24, 40, 24] isoLeaf26_179 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 20, 36, 16] ![28, 24, 40, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_16_16 : GridTree := .split 2 36 isoLeaf26_180 isoLeaf26_179
theorem isoSub26_16_16_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 32, 16] ![28, 24, 40, 24] isoSub26_16_16 := by
  change (![24, 20, 32, 16] : IV) (2 : I) ≤ 36 ∧ 36 ≤ (![28, 24, 40, 24] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 20, 32, 16] (Function.update ![28, 24, 40, 24] (2 : I) 36) isoLeaf26_180 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 20, 32, 16] (2 : I) 36) ![28, 24, 40, 24] isoLeaf26_179
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 40, 24] : IV) (2 : I) 36 = ![28, 24, 36, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_180_ok
  · have eq : Function.update (![24, 20, 32, 16] : IV) (2 : I) 36 = ![24, 20, 36, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_179_ok

def isoSub26_16_17 : GridTree := .split 1 20 isoLeaf26_181 isoSub26_16_16
theorem isoSub26_16_17_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] ![28, 24, 40, 24] isoSub26_16_17 := by
  change (![24, 16, 32, 16] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 40, 24] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![28, 24, 40, 24] (1 : I) 20) isoLeaf26_181 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (1 : I) 20) ![28, 24, 40, 24] isoSub26_16_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 40, 24] : IV) (1 : I) 20 = ![28, 20, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_181_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (1 : I) 20 = ![24, 20, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_16_ok

def isoLeaf26_178 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_178_ok : tree7 strictRay26 (1 : ℤ) ![28, 16, 32, 16] ![32, 24, 40, 24] isoLeaf26_178 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 16, 32, 16] ![32, 24, 40, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_16_19 : GridTree := .split 0 28 isoSub26_16_17 isoLeaf26_178
theorem isoSub26_16_19_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] ![32, 24, 40, 24] isoSub26_16_19 := by
  change (![24, 16, 32, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 40, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![32, 24, 40, 24] (0 : I) 28) isoSub26_16_17 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (0 : I) 28) ![32, 24, 40, 24] isoLeaf26_178
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 40, 24] : IV) (0 : I) 28 = ![28, 24, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_17_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (0 : I) 28 = ![28, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_178_ok

def isoLeaf26_177 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_177_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 24] ![32, 24, 40, 32] isoLeaf26_177 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 32, 24] ![32, 24, 40, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_16_21 : GridTree := .split 3 24 isoSub26_16_19 isoLeaf26_177
theorem isoSub26_16_21_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] ![32, 24, 40, 32] isoSub26_16_21 := by
  change (![24, 16, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 40, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![32, 24, 40, 32] (3 : I) 24) isoSub26_16_19 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (3 : I) 24) ![32, 24, 40, 32] isoLeaf26_177
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 40, 32] : IV) (3 : I) 24 = ![32, 24, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_19_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (3 : I) 24 = ![24, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_177_ok

def isoLeaf26_176 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_176_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 40, 16] ![32, 24, 48, 32] isoLeaf26_176 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 40, 16] ![32, 24, 48, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_16_23 : GridTree := .split 2 40 isoSub26_16_21 isoLeaf26_176
theorem isoSub26_16_23_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] ![32, 24, 48, 32] isoSub26_16_23 := by
  change (![24, 16, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 24, 48, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![32, 24, 48, 32] (2 : I) 40) isoSub26_16_21 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (2 : I) 40) ![32, 24, 48, 32] isoLeaf26_176
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 48, 32] : IV) (2 : I) 40 = ![32, 24, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_21_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (2 : I) 40 = ![24, 16, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_176_ok

def isoLeaf26_175 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_175_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 16] ![32, 32, 48, 32] isoLeaf26_175 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 32, 16] ![32, 32, 48, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_16_25 : GridTree := .split 1 24 isoSub26_16_23 isoLeaf26_175
theorem isoSub26_16_25_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] ![32, 32, 48, 32] isoSub26_16_25 := by
  change (![24, 16, 32, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![32, 32, 48, 32] (1 : I) 24) isoSub26_16_23 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (1 : I) 24) ![32, 32, 48, 32] isoLeaf26_175
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 32] : IV) (1 : I) 24 = ![32, 24, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_23_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (1 : I) 24 = ![24, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_175_ok

def isoSub26_16_26 : GridTree := .split 0 24 isoSub26_16_12 isoSub26_16_25
theorem isoSub26_16_26_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 16] ![32, 32, 48, 32] isoSub26_16_26 := by
  change (![16, 16, 32, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 16] (Function.update ![32, 32, 48, 32] (0 : I) 24) isoSub26_16_12 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 16] (0 : I) 24) ![32, 32, 48, 32] isoSub26_16_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 32] : IV) (0 : I) 24 = ![24, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_12_ok
  · have eq : Function.update (![16, 16, 32, 16] : IV) (0 : I) 24 = ![24, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_25_ok

end MathProofs.ConcaveCoverage.Box
