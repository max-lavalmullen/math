import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_169 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_169_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] ![24, 16, 48, 48] isoLeaf26_169 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] ![24, 16, 48, 48] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_168 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_168_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 32, 32] ![32, 8, 40, 48] isoLeaf26_168 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 0, 32, 32] ![32, 8, 40, 48] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf26_167 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_167_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 40, 32] ![32, 8, 48, 48] isoLeaf26_167 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 0, 40, 32] ![32, 8, 48, 48] (some (0 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_19_3 : GridTree := .split 2 40 isoLeaf26_168 isoLeaf26_167
theorem isoSub26_19_3_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 32, 32] ![32, 8, 48, 48] isoSub26_19_3 := by
  change (![24, 0, 32, 32] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 8, 48, 48] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 0, 32, 32] (Function.update ![32, 8, 48, 48] (2 : I) 40) isoLeaf26_168 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 0, 32, 32] (2 : I) 40) ![32, 8, 48, 48] isoLeaf26_167
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 8, 48, 48] : IV) (2 : I) 40 = ![32, 8, 40, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_168_ok
  · have eq : Function.update (![24, 0, 32, 32] : IV) (2 : I) 40 = ![24, 0, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_167_ok

def isoLeaf26_166 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_166_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 32] ![32, 16, 48, 48] isoLeaf26_166 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 32, 32] ![32, 16, 48, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_5 : GridTree := .split 1 8 isoSub26_19_3 isoLeaf26_166
theorem isoSub26_19_5_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 32, 32] ![32, 16, 48, 48] isoSub26_19_5 := by
  change (![24, 0, 32, 32] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![32, 16, 48, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 0, 32, 32] (Function.update ![32, 16, 48, 48] (1 : I) 8) isoSub26_19_3 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 0, 32, 32] (1 : I) 8) ![32, 16, 48, 48] isoLeaf26_166
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 48] : IV) (1 : I) 8 = ![32, 8, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_3_ok
  · have eq : Function.update (![24, 0, 32, 32] : IV) (1 : I) 8 = ![24, 8, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_166_ok

def isoSub26_19_6 : GridTree := .split 0 24 isoLeaf26_169 isoSub26_19_5
theorem isoSub26_19_6_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] ![32, 16, 48, 48] isoSub26_19_6 := by
  change (![16, 0, 32, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 48, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 16, 48, 48] (0 : I) 24) isoLeaf26_169 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (0 : I) 24) ![32, 16, 48, 48] isoSub26_19_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 48] : IV) (0 : I) 24 = ![24, 16, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_169_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (0 : I) 24 = ![24, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_5_ok

def isoLeaf26_165 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_165_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 48] ![32, 16, 48, 64] isoLeaf26_165 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 32, 48] ![32, 16, 48, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_19_8 : GridTree := .split 3 48 isoSub26_19_6 isoLeaf26_165
theorem isoSub26_19_8_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] ![32, 16, 48, 64] isoSub26_19_8 := by
  change (![16, 0, 32, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 48, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 16, 48, 64] (3 : I) 48) isoSub26_19_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (3 : I) 48) ![32, 16, 48, 64] isoLeaf26_165
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 64] : IV) (3 : I) 48 = ![32, 16, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_6_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (3 : I) 48 = ![16, 0, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_165_ok

def isoLeaf26_164 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_164_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 48, 32] ![32, 16, 64, 64] isoLeaf26_164 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 48, 32] ![32, 16, 64, 64] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_10 : GridTree := .split 2 48 isoSub26_19_8 isoLeaf26_164
theorem isoSub26_19_10_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] ![32, 16, 64, 64] isoSub26_19_10 := by
  change (![16, 0, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 16, 64, 64] (2 : I) 48) isoSub26_19_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (2 : I) 48) ![32, 16, 64, 64] isoLeaf26_164
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 64, 64] : IV) (2 : I) 48 = ![32, 16, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_8_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (2 : I) 48 = ![16, 0, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_164_ok

def isoLeaf26_163 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_163_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![20, 24, 40, 40] isoLeaf26_163 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![20, 24, 40, 40] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_162 : GridTree := .leaf (some (12 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_162_ok : tree7 strictRay26 (1 : ℤ) ![20, 16, 32, 32] ![24, 24, 40, 40] isoLeaf26_162 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 16, 32, 32] ![24, 24, 40, 40] (some (12 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_13 : GridTree := .split 0 20 isoLeaf26_163 isoLeaf26_162
theorem isoSub26_19_13_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![24, 24, 40, 40] isoSub26_19_13 := by
  change (![16, 16, 32, 32] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 24, 40, 40] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![24, 24, 40, 40] (0 : I) 20) isoLeaf26_163 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (0 : I) 20) ![24, 24, 40, 40] isoLeaf26_162
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 40, 40] : IV) (0 : I) 20 = ![20, 24, 40, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_163_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (0 : I) 20 = ![20, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_162_ok

def isoLeaf26_161 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_161_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 40] ![24, 24, 40, 48] isoLeaf26_161 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 32, 40] ![24, 24, 40, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_15 : GridTree := .split 3 40 isoSub26_19_13 isoLeaf26_161
theorem isoSub26_19_15_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![24, 24, 40, 48] isoSub26_19_15 := by
  change (![16, 16, 32, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 24, 40, 48] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![24, 24, 40, 48] (3 : I) 40) isoSub26_19_13 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (3 : I) 40) ![24, 24, 40, 48] isoLeaf26_161
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 40, 48] : IV) (3 : I) 40 = ![24, 24, 40, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_13_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (3 : I) 40 = ![16, 16, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_161_ok

def isoLeaf26_160 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_160_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 40, 32] ![24, 24, 48, 48] isoLeaf26_160 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 40, 32] ![24, 24, 48, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_17 : GridTree := .split 2 40 isoSub26_19_15 isoLeaf26_160
theorem isoSub26_19_17_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![24, 24, 48, 48] isoSub26_19_17 := by
  change (![16, 16, 32, 32] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 24, 48, 48] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![24, 24, 48, 48] (2 : I) 40) isoSub26_19_15 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (2 : I) 40) ![24, 24, 48, 48] isoLeaf26_160
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 48, 48] : IV) (2 : I) 40 = ![24, 24, 40, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_15_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (2 : I) 40 = ![16, 16, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_160_ok

def isoLeaf26_159 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_159_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 32, 32] ![24, 32, 48, 48] isoLeaf26_159 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 32, 32] ![24, 32, 48, 48] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_19 : GridTree := .split 1 24 isoSub26_19_17 isoLeaf26_159
theorem isoSub26_19_19_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![24, 32, 48, 48] isoSub26_19_19 := by
  change (![16, 16, 32, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 48, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![24, 32, 48, 48] (1 : I) 24) isoSub26_19_17 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (1 : I) 24) ![24, 32, 48, 48] isoLeaf26_159
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 48, 48] : IV) (1 : I) 24 = ![24, 24, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_17_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (1 : I) 24 = ![16, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_159_ok

def isoLeaf26_158 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_158_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 32] ![32, 32, 48, 48] isoLeaf26_158 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 32, 32] ![32, 32, 48, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_21 : GridTree := .split 0 24 isoSub26_19_19 isoLeaf26_158
theorem isoSub26_19_21_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![32, 32, 48, 48] isoSub26_19_21 := by
  change (![16, 16, 32, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![32, 32, 48, 48] (0 : I) 24) isoSub26_19_19 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (0 : I) 24) ![32, 32, 48, 48] isoLeaf26_158
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 48] : IV) (0 : I) 24 = ![24, 32, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_19_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (0 : I) 24 = ![24, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_158_ok

def isoLeaf26_157 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_157_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 48] ![32, 32, 48, 64] isoLeaf26_157 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 32, 48] ![32, 32, 48, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_23 : GridTree := .split 3 48 isoSub26_19_21 isoLeaf26_157
theorem isoSub26_19_23_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![32, 32, 48, 64] isoSub26_19_23 := by
  change (![16, 16, 32, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 48, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![32, 32, 48, 64] (3 : I) 48) isoSub26_19_21 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (3 : I) 48) ![32, 32, 48, 64] isoLeaf26_157
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 64] : IV) (3 : I) 48 = ![32, 32, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_21_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (3 : I) 48 = ![16, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_157_ok

def isoLeaf26_156 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_156_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 48, 32] ![32, 32, 64, 64] isoLeaf26_156 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 48, 32] ![32, 32, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_19_25 : GridTree := .split 2 48 isoSub26_19_23 isoLeaf26_156
theorem isoSub26_19_25_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] ![32, 32, 64, 64] isoSub26_19_25 := by
  change (![16, 16, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![32, 32, 64, 64] (2 : I) 48) isoSub26_19_23 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (2 : I) 48) ![32, 32, 64, 64] isoLeaf26_156
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 48 = ![32, 32, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_23_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (2 : I) 48 = ![16, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_156_ok

def isoSub26_19_26 : GridTree := .split 1 16 isoSub26_19_10 isoSub26_19_25
theorem isoSub26_19_26_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] ![32, 32, 64, 64] isoSub26_19_26 := by
  change (![16, 0, 32, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 32, 64, 64] (1 : I) 16) isoSub26_19_10 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (1 : I) 16) ![32, 32, 64, 64] isoSub26_19_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (1 : I) 16 = ![32, 16, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_10_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (1 : I) 16 = ![16, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_25_ok

end MathProofs.ConcaveCoverage.Box
