import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_235 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_235_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 16, 48] isoLeaf26_235 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 16, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_234 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_234_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 48] ![32, 16, 16, 64] isoLeaf26_234 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 0, 48] ![32, 16, 16, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_8_2 : GridTree := .split 3 48 isoLeaf26_235 isoLeaf26_234
theorem isoSub26_8_2_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 16, 64] isoSub26_8_2 := by
  change (![16, 0, 0, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 16, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 32] (Function.update ![32, 16, 16, 64] (3 : I) 48) isoLeaf26_235 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 0, 32] (3 : I) 48) ![32, 16, 16, 64] isoLeaf26_234
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 16, 64] : IV) (3 : I) 48 = ![32, 16, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_235_ok
  · have eq : Function.update (![16, 0, 0, 32] : IV) (3 : I) 48 = ![16, 0, 0, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_234_ok

def isoLeaf26_233 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_233_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 32] ![24, 16, 32, 48] isoLeaf26_233 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 16, 32] ![24, 16, 32, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_232 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_232_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 16, 32] ![32, 8, 32, 48] isoLeaf26_232 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 0, 16, 32] ![32, 8, 32, 48] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf26_231 : GridTree := .leaf (some (15 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_231_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 16, 32] ![32, 16, 24, 48] isoLeaf26_231 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 16, 32] ![32, 16, 24, 48] (some (15 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf26_230 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_230_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 32] ![28, 16, 32, 40] isoLeaf26_230 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 24, 32] ![28, 16, 32, 40] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_229 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_229_ok : tree7 strictRay26 (1 : ℤ) ![28, 8, 24, 32] ![32, 16, 32, 40] isoLeaf26_229 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 8, 24, 32] ![32, 16, 32, 40] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_8_8 : GridTree := .split 0 28 isoLeaf26_230 isoLeaf26_229
theorem isoSub26_8_8_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 32] ![32, 16, 32, 40] isoSub26_8_8 := by
  change (![24, 8, 24, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 16, 32, 40] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 32] (Function.update ![32, 16, 32, 40] (0 : I) 28) isoLeaf26_230 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 24, 32] (0 : I) 28) ![32, 16, 32, 40] isoLeaf26_229
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 40] : IV) (0 : I) 28 = ![28, 16, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_230_ok
  · have eq : Function.update (![24, 8, 24, 32] : IV) (0 : I) 28 = ![28, 8, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_229_ok

def isoLeaf26_228 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_228_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 40] ![32, 16, 32, 48] isoLeaf26_228 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 24, 40] ![32, 16, 32, 48] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_8_10 : GridTree := .split 3 40 isoSub26_8_8 isoLeaf26_228
theorem isoSub26_8_10_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 32] ![32, 16, 32, 48] isoSub26_8_10 := by
  change (![24, 8, 24, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 16, 32, 48] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 32] (Function.update ![32, 16, 32, 48] (3 : I) 40) isoSub26_8_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 24, 32] (3 : I) 40) ![32, 16, 32, 48] isoLeaf26_228
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 48] : IV) (3 : I) 40 = ![32, 16, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_8_8_ok
  · have eq : Function.update (![24, 8, 24, 32] : IV) (3 : I) 40 = ![24, 8, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_228_ok

def isoSub26_8_11 : GridTree := .split 2 24 isoLeaf26_231 isoSub26_8_10
theorem isoSub26_8_11_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 16, 32] ![32, 16, 32, 48] isoSub26_8_11 := by
  change (![24, 8, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 32, 48] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 16, 32] (Function.update ![32, 16, 32, 48] (2 : I) 24) isoLeaf26_231 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 16, 32] (2 : I) 24) ![32, 16, 32, 48] isoSub26_8_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 48] : IV) (2 : I) 24 = ![32, 16, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_231_ok
  · have eq : Function.update (![24, 8, 16, 32] : IV) (2 : I) 24 = ![24, 8, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_8_10_ok

def isoSub26_8_12 : GridTree := .split 1 8 isoLeaf26_232 isoSub26_8_11
theorem isoSub26_8_12_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 16, 32] ![32, 16, 32, 48] isoSub26_8_12 := by
  change (![24, 0, 16, 32] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![32, 16, 32, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 0, 16, 32] (Function.update ![32, 16, 32, 48] (1 : I) 8) isoLeaf26_232 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 0, 16, 32] (1 : I) 8) ![32, 16, 32, 48] isoSub26_8_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 48] : IV) (1 : I) 8 = ![32, 8, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_232_ok
  · have eq : Function.update (![24, 0, 16, 32] : IV) (1 : I) 8 = ![24, 8, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_8_11_ok

def isoSub26_8_13 : GridTree := .split 0 24 isoLeaf26_233 isoSub26_8_12
theorem isoSub26_8_13_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 32] ![32, 16, 32, 48] isoSub26_8_13 := by
  change (![16, 0, 16, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 32, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 32] (Function.update ![32, 16, 32, 48] (0 : I) 24) isoLeaf26_233 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 16, 32] (0 : I) 24) ![32, 16, 32, 48] isoSub26_8_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 48] : IV) (0 : I) 24 = ![24, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_233_ok
  · have eq : Function.update (![16, 0, 16, 32] : IV) (0 : I) 24 = ![24, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_8_12_ok

def isoLeaf26_227 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_227_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 48] ![32, 16, 32, 64] isoLeaf26_227 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 16, 48] ![32, 16, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_8_15 : GridTree := .split 3 48 isoSub26_8_13 isoLeaf26_227
theorem isoSub26_8_15_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 32] ![32, 16, 32, 64] isoSub26_8_15 := by
  change (![16, 0, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 32] (Function.update ![32, 16, 32, 64] (3 : I) 48) isoSub26_8_13 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 16, 32] (3 : I) 48) ![32, 16, 32, 64] isoLeaf26_227
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 64] : IV) (3 : I) 48 = ![32, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_8_13_ok
  · have eq : Function.update (![16, 0, 16, 32] : IV) (3 : I) 48 = ![16, 0, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_227_ok

def isoSub26_8_16 : GridTree := .split 2 16 isoSub26_8_2 isoSub26_8_15
theorem isoSub26_8_16_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 32, 64] isoSub26_8_16 := by
  change (![16, 0, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 16, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 32] (Function.update ![32, 16, 32, 64] (2 : I) 16) isoSub26_8_2 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 0, 32] (2 : I) 16) ![32, 16, 32, 64] isoSub26_8_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 64] : IV) (2 : I) 16 = ![32, 16, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_8_2_ok
  · have eq : Function.update (![16, 0, 0, 32] : IV) (2 : I) 16 = ![16, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_8_15_ok

end MathProofs.ConcaveCoverage.Box
