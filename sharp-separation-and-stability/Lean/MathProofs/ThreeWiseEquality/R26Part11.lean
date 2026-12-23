import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_211 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_211_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] ![28, 20, 24, 40] isoLeaf26_211 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] ![28, 20, 24, 40] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_210 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_210_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 16, 32] ![28, 24, 20, 40] isoLeaf26_210 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 20, 16, 32] ![28, 24, 20, 40] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_209 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_209_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 20, 32] ![28, 24, 24, 40] isoLeaf26_209 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 20, 20, 32] ![28, 24, 24, 40] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_11_3 : GridTree := .split 2 20 isoLeaf26_210 isoLeaf26_209
theorem isoSub26_11_3_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 16, 32] ![28, 24, 24, 40] isoSub26_11_3 := by
  change (![24, 20, 16, 32] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 24, 40] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 20, 16, 32] (Function.update ![28, 24, 24, 40] (2 : I) 20) isoLeaf26_210 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 20, 16, 32] (2 : I) 20) ![28, 24, 24, 40] isoLeaf26_209
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 24, 40] : IV) (2 : I) 20 = ![28, 24, 20, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_210_ok
  · have eq : Function.update (![24, 20, 16, 32] : IV) (2 : I) 20 = ![24, 20, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_209_ok

def isoSub26_11_4 : GridTree := .split 1 20 isoLeaf26_211 isoSub26_11_3
theorem isoSub26_11_4_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] ![28, 24, 24, 40] isoSub26_11_4 := by
  change (![24, 16, 16, 32] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 24, 40] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![28, 24, 24, 40] (1 : I) 20) isoLeaf26_211 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (1 : I) 20) ![28, 24, 24, 40] isoSub26_11_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 24, 40] : IV) (1 : I) 20 = ![28, 20, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_211_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (1 : I) 20 = ![24, 20, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_11_3_ok

def isoLeaf26_208 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_208_ok : tree7 strictRay26 (1 : ℤ) ![28, 16, 16, 32] ![32, 24, 24, 40] isoLeaf26_208 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 16, 16, 32] ![32, 24, 24, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_11_6 : GridTree := .split 0 28 isoSub26_11_4 isoLeaf26_208
theorem isoSub26_11_6_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] ![32, 24, 24, 40] isoSub26_11_6 := by
  change (![24, 16, 16, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 24, 40] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![32, 24, 24, 40] (0 : I) 28) isoSub26_11_4 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (0 : I) 28) ![32, 24, 24, 40] isoLeaf26_208
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 40] : IV) (0 : I) 28 = ![28, 24, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_11_4_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (0 : I) 28 = ![28, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_208_ok

def isoLeaf26_207 : GridTree := .leaf (some (6 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_207_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 40] ![32, 24, 24, 48] isoLeaf26_207 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 16, 40] ![32, 24, 24, 48] (some (6 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_11_8 : GridTree := .split 3 40 isoSub26_11_6 isoLeaf26_207
theorem isoSub26_11_8_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] ![32, 24, 24, 48] isoSub26_11_8 := by
  change (![24, 16, 16, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 24, 24, 48] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![32, 24, 24, 48] (3 : I) 40) isoSub26_11_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (3 : I) 40) ![32, 24, 24, 48] isoLeaf26_207
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 48] : IV) (3 : I) 40 = ![32, 24, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_11_6_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (3 : I) 40 = ![24, 16, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_207_ok

def isoLeaf26_206 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_206_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 32] ![32, 24, 32, 48] isoLeaf26_206 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 24, 32] ![32, 24, 32, 48] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_11_10 : GridTree := .split 2 24 isoSub26_11_8 isoLeaf26_206
theorem isoSub26_11_10_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] ![32, 24, 32, 48] isoSub26_11_10 := by
  change (![24, 16, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 32, 48] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![32, 24, 32, 48] (2 : I) 24) isoSub26_11_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (2 : I) 24) ![32, 24, 32, 48] isoLeaf26_206
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 48] : IV) (2 : I) 24 = ![32, 24, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_11_8_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (2 : I) 24 = ![24, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_206_ok

def isoLeaf26_205 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_205_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 32] ![32, 32, 32, 48] isoLeaf26_205 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 16, 32] ![32, 32, 32, 48] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_11_12 : GridTree := .split 1 24 isoSub26_11_10 isoLeaf26_205
theorem isoSub26_11_12_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] ![32, 32, 32, 48] isoSub26_11_12 := by
  change (![24, 16, 16, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![32, 32, 32, 48] (1 : I) 24) isoSub26_11_10 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (1 : I) 24) ![32, 32, 32, 48] isoLeaf26_205
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 48] : IV) (1 : I) 24 = ![32, 24, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_11_10_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (1 : I) 24 = ![24, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_205_ok

end MathProofs.ConcaveCoverage.Box
