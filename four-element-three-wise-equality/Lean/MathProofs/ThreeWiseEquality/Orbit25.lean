import MathProofs.ThreeWiseEquality.R25Part00
import MathProofs.ThreeWiseEquality.R25Part01
import MathProofs.ThreeWiseEquality.R25Part02
import MathProofs.ThreeWiseEquality.R25Part03

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoJoin25_0 : GridTree := .split 1 32 isoSub25_0_12 isoSub25_1_20
theorem isoJoin25_0_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] isoJoin25_0 := by
  change (![0, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) isoSub25_0_12 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] isoSub25_1_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_0_12_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_20_ok

def isoJoin25_1 : GridTree := .split 1 32 isoSub25_2_20 isoSub25_3_24
theorem isoJoin25_1_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] isoJoin25_1 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) isoSub25_2_20 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] isoSub25_3_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_20_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_24_ok

def isoJoin25_2 : GridTree := .split 0 32 isoJoin25_0 isoJoin25_1
theorem isoJoin25_2_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] isoJoin25_2 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) isoJoin25_0 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] isoJoin25_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin25_0_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin25_1_ok

def strictTree25 : GridTree := isoJoin25_2
theorem strictTree25_ok : tree7 strictRay25 (2 : ℤ) (fun _ => 0) (fun _ => 64) strictTree25 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact isoJoin25_2_ok
#print axioms strictTree25_ok

end MathProofs.ConcaveCoverage.Box
