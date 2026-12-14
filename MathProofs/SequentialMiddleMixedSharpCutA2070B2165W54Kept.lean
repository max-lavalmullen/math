import MathProofs.SequentialMiddleMixedSharpCutA2070B2165W54
import MathProofs.SequentialMiddleCurvatureA2070B2165W48BatchW49P128to131
import MathProofs.SequentialMiddleCurvatureA2070B2165W48BatchW49P132to135
import MathProofs.SequentialMiddleCurvatureA2070B2165W48BatchW49P136to139
import MathProofs.SequentialMiddleCurvatureA2070B2165W48Panel07BatchW49
import MathProofs.SequentialMiddleCurvatureA2070B2165W48Panel08BatchW49
import MathProofs.SequentialMiddleCurvatureA2070B2165W48Panel09BatchW49
import MathProofs.SequentialMiddleCurvatureA2070B2165W48Panel10BatchW49

open Set
namespace MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2070B2165W54
open DyadicBox
open MathProofs.SequentialRobustLearning.MiddleScalarA2070B2165W48
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem all_kept_rows (p : MiddleCurvTimeW48) (h : E ≤ timeRowIndex p) : KeptRow p := by
  rcases p with ⟨j,k,t⟩
  fin_cases j
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t
    · norm_num [E,timeRowIndex] at h
    · norm_num [E,timeRowIndex] at h
    · norm_num [E,timeRowIndex] at h
    · norm_num [E,timeRowIndex] at h
    · norm_num [E,timeRowIndex] at h
    · norm_num [E,timeRowIndex] at h
    · norm_num [E,timeRowIndex] at h
    · norm_num [E,timeRowIndex] at h
    · have e : MiddleCurvA2070B2165W48.P128.R = stateBox MiddleCurvA2070B2165W48.P128.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P128.K,MiddleCurvA2070B2165W48.P128.mask,MiddleCurvA2070B2165W48.P128.coeff,e ▸ MiddleCurvA2070B2165W48.P128.cert⟩
    · have e : MiddleCurvA2070B2165W48.P129.R = stateBox MiddleCurvA2070B2165W48.P129.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P129.K,MiddleCurvA2070B2165W48.P129.mask,MiddleCurvA2070B2165W48.P129.coeff,e ▸ MiddleCurvA2070B2165W48.P129.cert⟩
    · have e : MiddleCurvA2070B2165W48.P130.R = stateBox MiddleCurvA2070B2165W48.P130.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P130.K,MiddleCurvA2070B2165W48.P130.mask,MiddleCurvA2070B2165W48.P130.coeff,e ▸ MiddleCurvA2070B2165W48.P130.cert⟩
    · have e : MiddleCurvA2070B2165W48.P131.R = stateBox MiddleCurvA2070B2165W48.P131.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P131.K,MiddleCurvA2070B2165W48.P131.mask,MiddleCurvA2070B2165W48.P131.coeff,e ▸ MiddleCurvA2070B2165W48.P131.cert⟩
    · have e : MiddleCurvA2070B2165W48.P132.R = stateBox MiddleCurvA2070B2165W48.P132.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P132.K,MiddleCurvA2070B2165W48.P132.mask,MiddleCurvA2070B2165W48.P132.coeff,e ▸ MiddleCurvA2070B2165W48.P132.cert⟩
    · have e : MiddleCurvA2070B2165W48.P133.R = stateBox MiddleCurvA2070B2165W48.P133.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P133.K,MiddleCurvA2070B2165W48.P133.mask,MiddleCurvA2070B2165W48.P133.coeff,e ▸ MiddleCurvA2070B2165W48.P133.cert⟩
    · have e : MiddleCurvA2070B2165W48.P134.R = stateBox MiddleCurvA2070B2165W48.P134.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P134.K,MiddleCurvA2070B2165W48.P134.mask,MiddleCurvA2070B2165W48.P134.coeff,e ▸ MiddleCurvA2070B2165W48.P134.cert⟩
    · have e : MiddleCurvA2070B2165W48.P135.R = stateBox MiddleCurvA2070B2165W48.P135.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P135.K,MiddleCurvA2070B2165W48.P135.mask,MiddleCurvA2070B2165W48.P135.coeff,e ▸ MiddleCurvA2070B2165W48.P135.cert⟩
    · have e : MiddleCurvA2070B2165W48.P136.R = stateBox MiddleCurvA2070B2165W48.P136.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P136.K,MiddleCurvA2070B2165W48.P136.mask,MiddleCurvA2070B2165W48.P136.coeff,e ▸ MiddleCurvA2070B2165W48.P136.cert⟩
    · have e : MiddleCurvA2070B2165W48.P137.R = stateBox MiddleCurvA2070B2165W48.P137.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P137.K,MiddleCurvA2070B2165W48.P137.mask,MiddleCurvA2070B2165W48.P137.coeff,e ▸ MiddleCurvA2070B2165W48.P137.cert⟩
    · have e : MiddleCurvA2070B2165W48.P138.R = stateBox MiddleCurvA2070B2165W48.P138.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P138.K,MiddleCurvA2070B2165W48.P138.mask,MiddleCurvA2070B2165W48.P138.coeff,e ▸ MiddleCurvA2070B2165W48.P138.cert⟩
    · have e : MiddleCurvA2070B2165W48.P139.R = stateBox MiddleCurvA2070B2165W48.P139.p := by decide +kernel
      exact ⟨MiddleCurvA2070B2165W48.P139.K,MiddleCurvA2070B2165W48.P139.mask,MiddleCurvA2070B2165W48.P139.coeff,e ▸ MiddleCurvA2070B2165W48.P139.cert⟩
  · exact MiddleCurvAssemblyA2070B2165W47.Panel07.checked k t
  · exact MiddleCurvAssemblyA2070B2165W47.Panel08.checked k t
  · exact MiddleCurvAssemblyA2070B2165W47.Panel09.checked k t
  · exact MiddleCurvAssemblyA2070B2165W47.Panel10.checked k t
#print axioms all_kept_rows
end MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2070B2165W54
