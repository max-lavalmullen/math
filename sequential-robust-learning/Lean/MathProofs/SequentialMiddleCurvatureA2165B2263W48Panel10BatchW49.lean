import MathProofs.SequentialMiddleScalarA2165B2263W48Midpoint
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P200to203
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P204to207
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P208to211
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P212to215
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P216to219

open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvAssemblyA2165B2263W47.Panel10
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open MiddleScalarA2165B2263W48

private theorem r200 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P200.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P200.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P200.p = some (stateBox MiddleCurvA2165B2263W48.P200.p) := by
  have e : MiddleCurvA2165B2263W48.P200.R = stateBox MiddleCurvA2165B2263W48.P200.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P200.K,MiddleCurvA2165B2263W48.P200.mask,MiddleCurvA2165B2263W48.P200.coeff,e ▸ MiddleCurvA2165B2263W48.P200.cert⟩

private theorem r201 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P201.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P201.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P201.p = some (stateBox MiddleCurvA2165B2263W48.P201.p) := by
  have e : MiddleCurvA2165B2263W48.P201.R = stateBox MiddleCurvA2165B2263W48.P201.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P201.K,MiddleCurvA2165B2263W48.P201.mask,MiddleCurvA2165B2263W48.P201.coeff,e ▸ MiddleCurvA2165B2263W48.P201.cert⟩

private theorem r202 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P202.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P202.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P202.p = some (stateBox MiddleCurvA2165B2263W48.P202.p) := by
  have e : MiddleCurvA2165B2263W48.P202.R = stateBox MiddleCurvA2165B2263W48.P202.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P202.K,MiddleCurvA2165B2263W48.P202.mask,MiddleCurvA2165B2263W48.P202.coeff,e ▸ MiddleCurvA2165B2263W48.P202.cert⟩

private theorem r203 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P203.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P203.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P203.p = some (stateBox MiddleCurvA2165B2263W48.P203.p) := by
  have e : MiddleCurvA2165B2263W48.P203.R = stateBox MiddleCurvA2165B2263W48.P203.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P203.K,MiddleCurvA2165B2263W48.P203.mask,MiddleCurvA2165B2263W48.P203.coeff,e ▸ MiddleCurvA2165B2263W48.P203.cert⟩

private theorem r204 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P204.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P204.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P204.p = some (stateBox MiddleCurvA2165B2263W48.P204.p) := by
  have e : MiddleCurvA2165B2263W48.P204.R = stateBox MiddleCurvA2165B2263W48.P204.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P204.K,MiddleCurvA2165B2263W48.P204.mask,MiddleCurvA2165B2263W48.P204.coeff,e ▸ MiddleCurvA2165B2263W48.P204.cert⟩

private theorem r205 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P205.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P205.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P205.p = some (stateBox MiddleCurvA2165B2263W48.P205.p) := by
  have e : MiddleCurvA2165B2263W48.P205.R = stateBox MiddleCurvA2165B2263W48.P205.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P205.K,MiddleCurvA2165B2263W48.P205.mask,MiddleCurvA2165B2263W48.P205.coeff,e ▸ MiddleCurvA2165B2263W48.P205.cert⟩

private theorem r206 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P206.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P206.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P206.p = some (stateBox MiddleCurvA2165B2263W48.P206.p) := by
  have e : MiddleCurvA2165B2263W48.P206.R = stateBox MiddleCurvA2165B2263W48.P206.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P206.K,MiddleCurvA2165B2263W48.P206.mask,MiddleCurvA2165B2263W48.P206.coeff,e ▸ MiddleCurvA2165B2263W48.P206.cert⟩

private theorem r207 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P207.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P207.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P207.p = some (stateBox MiddleCurvA2165B2263W48.P207.p) := by
  have e : MiddleCurvA2165B2263W48.P207.R = stateBox MiddleCurvA2165B2263W48.P207.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P207.K,MiddleCurvA2165B2263W48.P207.mask,MiddleCurvA2165B2263W48.P207.coeff,e ▸ MiddleCurvA2165B2263W48.P207.cert⟩

private theorem r208 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P208.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P208.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P208.p = some (stateBox MiddleCurvA2165B2263W48.P208.p) := by
  have e : MiddleCurvA2165B2263W48.P208.R = stateBox MiddleCurvA2165B2263W48.P208.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P208.K,MiddleCurvA2165B2263W48.P208.mask,MiddleCurvA2165B2263W48.P208.coeff,e ▸ MiddleCurvA2165B2263W48.P208.cert⟩

private theorem r209 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P209.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P209.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P209.p = some (stateBox MiddleCurvA2165B2263W48.P209.p) := by
  have e : MiddleCurvA2165B2263W48.P209.R = stateBox MiddleCurvA2165B2263W48.P209.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P209.K,MiddleCurvA2165B2263W48.P209.mask,MiddleCurvA2165B2263W48.P209.coeff,e ▸ MiddleCurvA2165B2263W48.P209.cert⟩

private theorem r210 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P210.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P210.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P210.p = some (stateBox MiddleCurvA2165B2263W48.P210.p) := by
  have e : MiddleCurvA2165B2263W48.P210.R = stateBox MiddleCurvA2165B2263W48.P210.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P210.K,MiddleCurvA2165B2263W48.P210.mask,MiddleCurvA2165B2263W48.P210.coeff,e ▸ MiddleCurvA2165B2263W48.P210.cert⟩

private theorem r211 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P211.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P211.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P211.p = some (stateBox MiddleCurvA2165B2263W48.P211.p) := by
  have e : MiddleCurvA2165B2263W48.P211.R = stateBox MiddleCurvA2165B2263W48.P211.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P211.K,MiddleCurvA2165B2263W48.P211.mask,MiddleCurvA2165B2263W48.P211.coeff,e ▸ MiddleCurvA2165B2263W48.P211.cert⟩

private theorem r212 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P212.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P212.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P212.p = some (stateBox MiddleCurvA2165B2263W48.P212.p) := by
  have e : MiddleCurvA2165B2263W48.P212.R = stateBox MiddleCurvA2165B2263W48.P212.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P212.K,MiddleCurvA2165B2263W48.P212.mask,MiddleCurvA2165B2263W48.P212.coeff,e ▸ MiddleCurvA2165B2263W48.P212.cert⟩

private theorem r213 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P213.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P213.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P213.p = some (stateBox MiddleCurvA2165B2263W48.P213.p) := by
  have e : MiddleCurvA2165B2263W48.P213.R = stateBox MiddleCurvA2165B2263W48.P213.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P213.K,MiddleCurvA2165B2263W48.P213.mask,MiddleCurvA2165B2263W48.P213.coeff,e ▸ MiddleCurvA2165B2263W48.P213.cert⟩

private theorem r214 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P214.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P214.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P214.p = some (stateBox MiddleCurvA2165B2263W48.P214.p) := by
  have e : MiddleCurvA2165B2263W48.P214.R = stateBox MiddleCurvA2165B2263W48.P214.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P214.K,MiddleCurvA2165B2263W48.P214.mask,MiddleCurvA2165B2263W48.P214.coeff,e ▸ MiddleCurvA2165B2263W48.P214.cert⟩

private theorem r215 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P215.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P215.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P215.p = some (stateBox MiddleCurvA2165B2263W48.P215.p) := by
  have e : MiddleCurvA2165B2263W48.P215.R = stateBox MiddleCurvA2165B2263W48.P215.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P215.K,MiddleCurvA2165B2263W48.P215.mask,MiddleCurvA2165B2263W48.P215.coeff,e ▸ MiddleCurvA2165B2263W48.P215.cert⟩

private theorem r216 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P216.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P216.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P216.p = some (stateBox MiddleCurvA2165B2263W48.P216.p) := by
  have e : MiddleCurvA2165B2263W48.P216.R = stateBox MiddleCurvA2165B2263W48.P216.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P216.K,MiddleCurvA2165B2263W48.P216.mask,MiddleCurvA2165B2263W48.P216.coeff,e ▸ MiddleCurvA2165B2263W48.P216.cert⟩

private theorem r217 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P217.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P217.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P217.p = some (stateBox MiddleCurvA2165B2263W48.P217.p) := by
  have e : MiddleCurvA2165B2263W48.P217.R = stateBox MiddleCurvA2165B2263W48.P217.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P217.K,MiddleCurvA2165B2263W48.P217.mask,MiddleCurvA2165B2263W48.P217.coeff,e ▸ MiddleCurvA2165B2263W48.P217.cert⟩

private theorem r218 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P218.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P218.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P218.p = some (stateBox MiddleCurvA2165B2263W48.P218.p) := by
  have e : MiddleCurvA2165B2263W48.P218.R = stateBox MiddleCurvA2165B2263W48.P218.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P218.K,MiddleCurvA2165B2263W48.P218.mask,MiddleCurvA2165B2263W48.P218.coeff,e ▸ MiddleCurvA2165B2263W48.P218.cert⟩

private theorem r219 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P219.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P219.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P219.p = some (stateBox MiddleCurvA2165B2263W48.P219.p) := by
  have e : MiddleCurvA2165B2263W48.P219.R = stateBox MiddleCurvA2165B2263W48.P219.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P219.K,MiddleCurvA2165B2263W48.P219.mask,MiddleCurvA2165B2263W48.P219.coeff,e ▸ MiddleCurvA2165B2263W48.P219.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : MiddleCurvTimeW48 := (⟨10,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some (stateBox p) := by
  fin_cases k <;> cases t
  · exact r200
  · exact r201
  · exact r202
  · exact r203
  · exact r204
  · exact r205
  · exact r206
  · exact r207
  · exact r208
  · exact r209
  · exact r210
  · exact r211
  · exact r212
  · exact r213
  · exact r214
  · exact r215
  · exact r216
  · exact r217
  · exact r218
  · exact r219
#print axioms checked
end MathProofs.SequentialRobustLearning.MiddleCurvAssemblyA2165B2263W47.Panel10
