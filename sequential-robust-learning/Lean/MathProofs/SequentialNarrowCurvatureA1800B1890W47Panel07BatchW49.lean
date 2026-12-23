import MathProofs.SequentialNarrowScalarA1800B1890W47Midpoint
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P140to143
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P144to147
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P148to151
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P152to155
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P156to159

open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel07
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open NarrowScalarA1800B1890W47

private theorem r140 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P140.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P140.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P140.p = some (stateBox NarrowCurvA1800B1890W47.P140.p) := by
  have e : NarrowCurvA1800B1890W47.P140.R = stateBox NarrowCurvA1800B1890W47.P140.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P140.K,NarrowCurvA1800B1890W47.P140.mask,NarrowCurvA1800B1890W47.P140.coeff,e ▸ NarrowCurvA1800B1890W47.P140.cert⟩

private theorem r141 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P141.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P141.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P141.p = some (stateBox NarrowCurvA1800B1890W47.P141.p) := by
  have e : NarrowCurvA1800B1890W47.P141.R = stateBox NarrowCurvA1800B1890W47.P141.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P141.K,NarrowCurvA1800B1890W47.P141.mask,NarrowCurvA1800B1890W47.P141.coeff,e ▸ NarrowCurvA1800B1890W47.P141.cert⟩

private theorem r142 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P142.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P142.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P142.p = some (stateBox NarrowCurvA1800B1890W47.P142.p) := by
  have e : NarrowCurvA1800B1890W47.P142.R = stateBox NarrowCurvA1800B1890W47.P142.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P142.K,NarrowCurvA1800B1890W47.P142.mask,NarrowCurvA1800B1890W47.P142.coeff,e ▸ NarrowCurvA1800B1890W47.P142.cert⟩

private theorem r143 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P143.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P143.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P143.p = some (stateBox NarrowCurvA1800B1890W47.P143.p) := by
  have e : NarrowCurvA1800B1890W47.P143.R = stateBox NarrowCurvA1800B1890W47.P143.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P143.K,NarrowCurvA1800B1890W47.P143.mask,NarrowCurvA1800B1890W47.P143.coeff,e ▸ NarrowCurvA1800B1890W47.P143.cert⟩

private theorem r144 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P144.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P144.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P144.p = some (stateBox NarrowCurvA1800B1890W47.P144.p) := by
  have e : NarrowCurvA1800B1890W47.P144.R = stateBox NarrowCurvA1800B1890W47.P144.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P144.K,NarrowCurvA1800B1890W47.P144.mask,NarrowCurvA1800B1890W47.P144.coeff,e ▸ NarrowCurvA1800B1890W47.P144.cert⟩

private theorem r145 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P145.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P145.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P145.p = some (stateBox NarrowCurvA1800B1890W47.P145.p) := by
  have e : NarrowCurvA1800B1890W47.P145.R = stateBox NarrowCurvA1800B1890W47.P145.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P145.K,NarrowCurvA1800B1890W47.P145.mask,NarrowCurvA1800B1890W47.P145.coeff,e ▸ NarrowCurvA1800B1890W47.P145.cert⟩

private theorem r146 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P146.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P146.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P146.p = some (stateBox NarrowCurvA1800B1890W47.P146.p) := by
  have e : NarrowCurvA1800B1890W47.P146.R = stateBox NarrowCurvA1800B1890W47.P146.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P146.K,NarrowCurvA1800B1890W47.P146.mask,NarrowCurvA1800B1890W47.P146.coeff,e ▸ NarrowCurvA1800B1890W47.P146.cert⟩

private theorem r147 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P147.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P147.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P147.p = some (stateBox NarrowCurvA1800B1890W47.P147.p) := by
  have e : NarrowCurvA1800B1890W47.P147.R = stateBox NarrowCurvA1800B1890W47.P147.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P147.K,NarrowCurvA1800B1890W47.P147.mask,NarrowCurvA1800B1890W47.P147.coeff,e ▸ NarrowCurvA1800B1890W47.P147.cert⟩

private theorem r148 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P148.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P148.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P148.p = some (stateBox NarrowCurvA1800B1890W47.P148.p) := by
  have e : NarrowCurvA1800B1890W47.P148.R = stateBox NarrowCurvA1800B1890W47.P148.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P148.K,NarrowCurvA1800B1890W47.P148.mask,NarrowCurvA1800B1890W47.P148.coeff,e ▸ NarrowCurvA1800B1890W47.P148.cert⟩

private theorem r149 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P149.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P149.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P149.p = some (stateBox NarrowCurvA1800B1890W47.P149.p) := by
  have e : NarrowCurvA1800B1890W47.P149.R = stateBox NarrowCurvA1800B1890W47.P149.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P149.K,NarrowCurvA1800B1890W47.P149.mask,NarrowCurvA1800B1890W47.P149.coeff,e ▸ NarrowCurvA1800B1890W47.P149.cert⟩

private theorem r150 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P150.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P150.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P150.p = some (stateBox NarrowCurvA1800B1890W47.P150.p) := by
  have e : NarrowCurvA1800B1890W47.P150.R = stateBox NarrowCurvA1800B1890W47.P150.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P150.K,NarrowCurvA1800B1890W47.P150.mask,NarrowCurvA1800B1890W47.P150.coeff,e ▸ NarrowCurvA1800B1890W47.P150.cert⟩

private theorem r151 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P151.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P151.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P151.p = some (stateBox NarrowCurvA1800B1890W47.P151.p) := by
  have e : NarrowCurvA1800B1890W47.P151.R = stateBox NarrowCurvA1800B1890W47.P151.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P151.K,NarrowCurvA1800B1890W47.P151.mask,NarrowCurvA1800B1890W47.P151.coeff,e ▸ NarrowCurvA1800B1890W47.P151.cert⟩

private theorem r152 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P152.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P152.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P152.p = some (stateBox NarrowCurvA1800B1890W47.P152.p) := by
  have e : NarrowCurvA1800B1890W47.P152.R = stateBox NarrowCurvA1800B1890W47.P152.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P152.K,NarrowCurvA1800B1890W47.P152.mask,NarrowCurvA1800B1890W47.P152.coeff,e ▸ NarrowCurvA1800B1890W47.P152.cert⟩

private theorem r153 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P153.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P153.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P153.p = some (stateBox NarrowCurvA1800B1890W47.P153.p) := by
  have e : NarrowCurvA1800B1890W47.P153.R = stateBox NarrowCurvA1800B1890W47.P153.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P153.K,NarrowCurvA1800B1890W47.P153.mask,NarrowCurvA1800B1890W47.P153.coeff,e ▸ NarrowCurvA1800B1890W47.P153.cert⟩

private theorem r154 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P154.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P154.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P154.p = some (stateBox NarrowCurvA1800B1890W47.P154.p) := by
  have e : NarrowCurvA1800B1890W47.P154.R = stateBox NarrowCurvA1800B1890W47.P154.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P154.K,NarrowCurvA1800B1890W47.P154.mask,NarrowCurvA1800B1890W47.P154.coeff,e ▸ NarrowCurvA1800B1890W47.P154.cert⟩

private theorem r155 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P155.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P155.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P155.p = some (stateBox NarrowCurvA1800B1890W47.P155.p) := by
  have e : NarrowCurvA1800B1890W47.P155.R = stateBox NarrowCurvA1800B1890W47.P155.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P155.K,NarrowCurvA1800B1890W47.P155.mask,NarrowCurvA1800B1890W47.P155.coeff,e ▸ NarrowCurvA1800B1890W47.P155.cert⟩

private theorem r156 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P156.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P156.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P156.p = some (stateBox NarrowCurvA1800B1890W47.P156.p) := by
  have e : NarrowCurvA1800B1890W47.P156.R = stateBox NarrowCurvA1800B1890W47.P156.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P156.K,NarrowCurvA1800B1890W47.P156.mask,NarrowCurvA1800B1890W47.P156.coeff,e ▸ NarrowCurvA1800B1890W47.P156.cert⟩

private theorem r157 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P157.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P157.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P157.p = some (stateBox NarrowCurvA1800B1890W47.P157.p) := by
  have e : NarrowCurvA1800B1890W47.P157.R = stateBox NarrowCurvA1800B1890W47.P157.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P157.K,NarrowCurvA1800B1890W47.P157.mask,NarrowCurvA1800B1890W47.P157.coeff,e ▸ NarrowCurvA1800B1890W47.P157.cert⟩

private theorem r158 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P158.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P158.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P158.p = some (stateBox NarrowCurvA1800B1890W47.P158.p) := by
  have e : NarrowCurvA1800B1890W47.P158.R = stateBox NarrowCurvA1800B1890W47.P158.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P158.K,NarrowCurvA1800B1890W47.P158.mask,NarrowCurvA1800B1890W47.P158.coeff,e ▸ NarrowCurvA1800B1890W47.P158.cert⟩

private theorem r159 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P159.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P159.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P159.p = some (stateBox NarrowCurvA1800B1890W47.P159.p) := by
  have e : NarrowCurvA1800B1890W47.P159.R = stateBox NarrowCurvA1800B1890W47.P159.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P159.K,NarrowCurvA1800B1890W47.P159.mask,NarrowCurvA1800B1890W47.P159.coeff,e ▸ NarrowCurvA1800B1890W47.P159.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : NarrowCurvTimeW47 := (⟨7,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some (stateBox p) := by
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
end MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel07
