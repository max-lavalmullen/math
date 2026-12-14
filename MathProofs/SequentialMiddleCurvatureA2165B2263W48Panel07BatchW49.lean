import MathProofs.SequentialMiddleScalarA2165B2263W48Midpoint
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P140to143
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P144to147
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P148to151
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P152to155
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P156to159

open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvAssemblyA2165B2263W47.Panel07
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open MiddleScalarA2165B2263W48

private theorem r140 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P140.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P140.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P140.p = some (stateBox MiddleCurvA2165B2263W48.P140.p) := by
  have e : MiddleCurvA2165B2263W48.P140.R = stateBox MiddleCurvA2165B2263W48.P140.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P140.K,MiddleCurvA2165B2263W48.P140.mask,MiddleCurvA2165B2263W48.P140.coeff,e ▸ MiddleCurvA2165B2263W48.P140.cert⟩

private theorem r141 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P141.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P141.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P141.p = some (stateBox MiddleCurvA2165B2263W48.P141.p) := by
  have e : MiddleCurvA2165B2263W48.P141.R = stateBox MiddleCurvA2165B2263W48.P141.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P141.K,MiddleCurvA2165B2263W48.P141.mask,MiddleCurvA2165B2263W48.P141.coeff,e ▸ MiddleCurvA2165B2263W48.P141.cert⟩

private theorem r142 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P142.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P142.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P142.p = some (stateBox MiddleCurvA2165B2263W48.P142.p) := by
  have e : MiddleCurvA2165B2263W48.P142.R = stateBox MiddleCurvA2165B2263W48.P142.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P142.K,MiddleCurvA2165B2263W48.P142.mask,MiddleCurvA2165B2263W48.P142.coeff,e ▸ MiddleCurvA2165B2263W48.P142.cert⟩

private theorem r143 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P143.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P143.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P143.p = some (stateBox MiddleCurvA2165B2263W48.P143.p) := by
  have e : MiddleCurvA2165B2263W48.P143.R = stateBox MiddleCurvA2165B2263W48.P143.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P143.K,MiddleCurvA2165B2263W48.P143.mask,MiddleCurvA2165B2263W48.P143.coeff,e ▸ MiddleCurvA2165B2263W48.P143.cert⟩

private theorem r144 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P144.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P144.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P144.p = some (stateBox MiddleCurvA2165B2263W48.P144.p) := by
  have e : MiddleCurvA2165B2263W48.P144.R = stateBox MiddleCurvA2165B2263W48.P144.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P144.K,MiddleCurvA2165B2263W48.P144.mask,MiddleCurvA2165B2263W48.P144.coeff,e ▸ MiddleCurvA2165B2263W48.P144.cert⟩

private theorem r145 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P145.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P145.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P145.p = some (stateBox MiddleCurvA2165B2263W48.P145.p) := by
  have e : MiddleCurvA2165B2263W48.P145.R = stateBox MiddleCurvA2165B2263W48.P145.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P145.K,MiddleCurvA2165B2263W48.P145.mask,MiddleCurvA2165B2263W48.P145.coeff,e ▸ MiddleCurvA2165B2263W48.P145.cert⟩

private theorem r146 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P146.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P146.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P146.p = some (stateBox MiddleCurvA2165B2263W48.P146.p) := by
  have e : MiddleCurvA2165B2263W48.P146.R = stateBox MiddleCurvA2165B2263W48.P146.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P146.K,MiddleCurvA2165B2263W48.P146.mask,MiddleCurvA2165B2263W48.P146.coeff,e ▸ MiddleCurvA2165B2263W48.P146.cert⟩

private theorem r147 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P147.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P147.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P147.p = some (stateBox MiddleCurvA2165B2263W48.P147.p) := by
  have e : MiddleCurvA2165B2263W48.P147.R = stateBox MiddleCurvA2165B2263W48.P147.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P147.K,MiddleCurvA2165B2263W48.P147.mask,MiddleCurvA2165B2263W48.P147.coeff,e ▸ MiddleCurvA2165B2263W48.P147.cert⟩

private theorem r148 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P148.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P148.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P148.p = some (stateBox MiddleCurvA2165B2263W48.P148.p) := by
  have e : MiddleCurvA2165B2263W48.P148.R = stateBox MiddleCurvA2165B2263W48.P148.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P148.K,MiddleCurvA2165B2263W48.P148.mask,MiddleCurvA2165B2263W48.P148.coeff,e ▸ MiddleCurvA2165B2263W48.P148.cert⟩

private theorem r149 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P149.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P149.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P149.p = some (stateBox MiddleCurvA2165B2263W48.P149.p) := by
  have e : MiddleCurvA2165B2263W48.P149.R = stateBox MiddleCurvA2165B2263W48.P149.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P149.K,MiddleCurvA2165B2263W48.P149.mask,MiddleCurvA2165B2263W48.P149.coeff,e ▸ MiddleCurvA2165B2263W48.P149.cert⟩

private theorem r150 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P150.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P150.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P150.p = some (stateBox MiddleCurvA2165B2263W48.P150.p) := by
  have e : MiddleCurvA2165B2263W48.P150.R = stateBox MiddleCurvA2165B2263W48.P150.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P150.K,MiddleCurvA2165B2263W48.P150.mask,MiddleCurvA2165B2263W48.P150.coeff,e ▸ MiddleCurvA2165B2263W48.P150.cert⟩

private theorem r151 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P151.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P151.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P151.p = some (stateBox MiddleCurvA2165B2263W48.P151.p) := by
  have e : MiddleCurvA2165B2263W48.P151.R = stateBox MiddleCurvA2165B2263W48.P151.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P151.K,MiddleCurvA2165B2263W48.P151.mask,MiddleCurvA2165B2263W48.P151.coeff,e ▸ MiddleCurvA2165B2263W48.P151.cert⟩

private theorem r152 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P152.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P152.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P152.p = some (stateBox MiddleCurvA2165B2263W48.P152.p) := by
  have e : MiddleCurvA2165B2263W48.P152.R = stateBox MiddleCurvA2165B2263W48.P152.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P152.K,MiddleCurvA2165B2263W48.P152.mask,MiddleCurvA2165B2263W48.P152.coeff,e ▸ MiddleCurvA2165B2263W48.P152.cert⟩

private theorem r153 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P153.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P153.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P153.p = some (stateBox MiddleCurvA2165B2263W48.P153.p) := by
  have e : MiddleCurvA2165B2263W48.P153.R = stateBox MiddleCurvA2165B2263W48.P153.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P153.K,MiddleCurvA2165B2263W48.P153.mask,MiddleCurvA2165B2263W48.P153.coeff,e ▸ MiddleCurvA2165B2263W48.P153.cert⟩

private theorem r154 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P154.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P154.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P154.p = some (stateBox MiddleCurvA2165B2263W48.P154.p) := by
  have e : MiddleCurvA2165B2263W48.P154.R = stateBox MiddleCurvA2165B2263W48.P154.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P154.K,MiddleCurvA2165B2263W48.P154.mask,MiddleCurvA2165B2263W48.P154.coeff,e ▸ MiddleCurvA2165B2263W48.P154.cert⟩

private theorem r155 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P155.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P155.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P155.p = some (stateBox MiddleCurvA2165B2263W48.P155.p) := by
  have e : MiddleCurvA2165B2263W48.P155.R = stateBox MiddleCurvA2165B2263W48.P155.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P155.K,MiddleCurvA2165B2263W48.P155.mask,MiddleCurvA2165B2263W48.P155.coeff,e ▸ MiddleCurvA2165B2263W48.P155.cert⟩

private theorem r156 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P156.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P156.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P156.p = some (stateBox MiddleCurvA2165B2263W48.P156.p) := by
  have e : MiddleCurvA2165B2263W48.P156.R = stateBox MiddleCurvA2165B2263W48.P156.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P156.K,MiddleCurvA2165B2263W48.P156.mask,MiddleCurvA2165B2263W48.P156.coeff,e ▸ MiddleCurvA2165B2263W48.P156.cert⟩

private theorem r157 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P157.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P157.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P157.p = some (stateBox MiddleCurvA2165B2263W48.P157.p) := by
  have e : MiddleCurvA2165B2263W48.P157.R = stateBox MiddleCurvA2165B2263W48.P157.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P157.K,MiddleCurvA2165B2263W48.P157.mask,MiddleCurvA2165B2263W48.P157.coeff,e ▸ MiddleCurvA2165B2263W48.P157.cert⟩

private theorem r158 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P158.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P158.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P158.p = some (stateBox MiddleCurvA2165B2263W48.P158.p) := by
  have e : MiddleCurvA2165B2263W48.P158.R = stateBox MiddleCurvA2165B2263W48.P158.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P158.K,MiddleCurvA2165B2263W48.P158.mask,MiddleCurvA2165B2263W48.P158.coeff,e ▸ MiddleCurvA2165B2263W48.P158.cert⟩

private theorem r159 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P159.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P159.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P159.p = some (stateBox MiddleCurvA2165B2263W48.P159.p) := by
  have e : MiddleCurvA2165B2263W48.P159.R = stateBox MiddleCurvA2165B2263W48.P159.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P159.K,MiddleCurvA2165B2263W48.P159.mask,MiddleCurvA2165B2263W48.P159.coeff,e ▸ MiddleCurvA2165B2263W48.P159.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : MiddleCurvTimeW48 := (⟨7,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some (stateBox p) := by
  fin_cases k <;> cases t
  · exact r140
  · exact r141
  · exact r142
  · exact r143
  · exact r144
  · exact r145
  · exact r146
  · exact r147
  · exact r148
  · exact r149
  · exact r150
  · exact r151
  · exact r152
  · exact r153
  · exact r154
  · exact r155
  · exact r156
  · exact r157
  · exact r158
  · exact r159
#print axioms checked
end MathProofs.SequentialRobustLearning.MiddleCurvAssemblyA2165B2263W47.Panel07
