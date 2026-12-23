import MathProofs.SequentialNarrowScalarA1800B1890W47Midpoint
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P060to063
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P064to067
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P068to071
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P072to075
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P076to079

open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel03
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open NarrowScalarA1800B1890W47

private theorem r060 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P060.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P060.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P060.p = some (stateBox NarrowCurvA1800B1890W47.P060.p) := by
  have e : NarrowCurvA1800B1890W47.P060.R = stateBox NarrowCurvA1800B1890W47.P060.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P060.K,NarrowCurvA1800B1890W47.P060.mask,NarrowCurvA1800B1890W47.P060.coeff,e ▸ NarrowCurvA1800B1890W47.P060.cert⟩

private theorem r061 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P061.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P061.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P061.p = some (stateBox NarrowCurvA1800B1890W47.P061.p) := by
  have e : NarrowCurvA1800B1890W47.P061.R = stateBox NarrowCurvA1800B1890W47.P061.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P061.K,NarrowCurvA1800B1890W47.P061.mask,NarrowCurvA1800B1890W47.P061.coeff,e ▸ NarrowCurvA1800B1890W47.P061.cert⟩

private theorem r062 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P062.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P062.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P062.p = some (stateBox NarrowCurvA1800B1890W47.P062.p) := by
  have e : NarrowCurvA1800B1890W47.P062.R = stateBox NarrowCurvA1800B1890W47.P062.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P062.K,NarrowCurvA1800B1890W47.P062.mask,NarrowCurvA1800B1890W47.P062.coeff,e ▸ NarrowCurvA1800B1890W47.P062.cert⟩

private theorem r063 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P063.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P063.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P063.p = some (stateBox NarrowCurvA1800B1890W47.P063.p) := by
  have e : NarrowCurvA1800B1890W47.P063.R = stateBox NarrowCurvA1800B1890W47.P063.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P063.K,NarrowCurvA1800B1890W47.P063.mask,NarrowCurvA1800B1890W47.P063.coeff,e ▸ NarrowCurvA1800B1890W47.P063.cert⟩

private theorem r064 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P064.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P064.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P064.p = some (stateBox NarrowCurvA1800B1890W47.P064.p) := by
  have e : NarrowCurvA1800B1890W47.P064.R = stateBox NarrowCurvA1800B1890W47.P064.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P064.K,NarrowCurvA1800B1890W47.P064.mask,NarrowCurvA1800B1890W47.P064.coeff,e ▸ NarrowCurvA1800B1890W47.P064.cert⟩

private theorem r065 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P065.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P065.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P065.p = some (stateBox NarrowCurvA1800B1890W47.P065.p) := by
  have e : NarrowCurvA1800B1890W47.P065.R = stateBox NarrowCurvA1800B1890W47.P065.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P065.K,NarrowCurvA1800B1890W47.P065.mask,NarrowCurvA1800B1890W47.P065.coeff,e ▸ NarrowCurvA1800B1890W47.P065.cert⟩

private theorem r066 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P066.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P066.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P066.p = some (stateBox NarrowCurvA1800B1890W47.P066.p) := by
  have e : NarrowCurvA1800B1890W47.P066.R = stateBox NarrowCurvA1800B1890W47.P066.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P066.K,NarrowCurvA1800B1890W47.P066.mask,NarrowCurvA1800B1890W47.P066.coeff,e ▸ NarrowCurvA1800B1890W47.P066.cert⟩

private theorem r067 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P067.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P067.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P067.p = some (stateBox NarrowCurvA1800B1890W47.P067.p) := by
  have e : NarrowCurvA1800B1890W47.P067.R = stateBox NarrowCurvA1800B1890W47.P067.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P067.K,NarrowCurvA1800B1890W47.P067.mask,NarrowCurvA1800B1890W47.P067.coeff,e ▸ NarrowCurvA1800B1890W47.P067.cert⟩

private theorem r068 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P068.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P068.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P068.p = some (stateBox NarrowCurvA1800B1890W47.P068.p) := by
  have e : NarrowCurvA1800B1890W47.P068.R = stateBox NarrowCurvA1800B1890W47.P068.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P068.K,NarrowCurvA1800B1890W47.P068.mask,NarrowCurvA1800B1890W47.P068.coeff,e ▸ NarrowCurvA1800B1890W47.P068.cert⟩

private theorem r069 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P069.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P069.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P069.p = some (stateBox NarrowCurvA1800B1890W47.P069.p) := by
  have e : NarrowCurvA1800B1890W47.P069.R = stateBox NarrowCurvA1800B1890W47.P069.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P069.K,NarrowCurvA1800B1890W47.P069.mask,NarrowCurvA1800B1890W47.P069.coeff,e ▸ NarrowCurvA1800B1890W47.P069.cert⟩

private theorem r070 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P070.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P070.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P070.p = some (stateBox NarrowCurvA1800B1890W47.P070.p) := by
  have e : NarrowCurvA1800B1890W47.P070.R = stateBox NarrowCurvA1800B1890W47.P070.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P070.K,NarrowCurvA1800B1890W47.P070.mask,NarrowCurvA1800B1890W47.P070.coeff,e ▸ NarrowCurvA1800B1890W47.P070.cert⟩

private theorem r071 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P071.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P071.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P071.p = some (stateBox NarrowCurvA1800B1890W47.P071.p) := by
  have e : NarrowCurvA1800B1890W47.P071.R = stateBox NarrowCurvA1800B1890W47.P071.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P071.K,NarrowCurvA1800B1890W47.P071.mask,NarrowCurvA1800B1890W47.P071.coeff,e ▸ NarrowCurvA1800B1890W47.P071.cert⟩

private theorem r072 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P072.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P072.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P072.p = some (stateBox NarrowCurvA1800B1890W47.P072.p) := by
  have e : NarrowCurvA1800B1890W47.P072.R = stateBox NarrowCurvA1800B1890W47.P072.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P072.K,NarrowCurvA1800B1890W47.P072.mask,NarrowCurvA1800B1890W47.P072.coeff,e ▸ NarrowCurvA1800B1890W47.P072.cert⟩

private theorem r073 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P073.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P073.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P073.p = some (stateBox NarrowCurvA1800B1890W47.P073.p) := by
  have e : NarrowCurvA1800B1890W47.P073.R = stateBox NarrowCurvA1800B1890W47.P073.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P073.K,NarrowCurvA1800B1890W47.P073.mask,NarrowCurvA1800B1890W47.P073.coeff,e ▸ NarrowCurvA1800B1890W47.P073.cert⟩

private theorem r074 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P074.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P074.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P074.p = some (stateBox NarrowCurvA1800B1890W47.P074.p) := by
  have e : NarrowCurvA1800B1890W47.P074.R = stateBox NarrowCurvA1800B1890W47.P074.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P074.K,NarrowCurvA1800B1890W47.P074.mask,NarrowCurvA1800B1890W47.P074.coeff,e ▸ NarrowCurvA1800B1890W47.P074.cert⟩

private theorem r075 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P075.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P075.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P075.p = some (stateBox NarrowCurvA1800B1890W47.P075.p) := by
  have e : NarrowCurvA1800B1890W47.P075.R = stateBox NarrowCurvA1800B1890W47.P075.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P075.K,NarrowCurvA1800B1890W47.P075.mask,NarrowCurvA1800B1890W47.P075.coeff,e ▸ NarrowCurvA1800B1890W47.P075.cert⟩

private theorem r076 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P076.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P076.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P076.p = some (stateBox NarrowCurvA1800B1890W47.P076.p) := by
  have e : NarrowCurvA1800B1890W47.P076.R = stateBox NarrowCurvA1800B1890W47.P076.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P076.K,NarrowCurvA1800B1890W47.P076.mask,NarrowCurvA1800B1890W47.P076.coeff,e ▸ NarrowCurvA1800B1890W47.P076.cert⟩

private theorem r077 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P077.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P077.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P077.p = some (stateBox NarrowCurvA1800B1890W47.P077.p) := by
  have e : NarrowCurvA1800B1890W47.P077.R = stateBox NarrowCurvA1800B1890W47.P077.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P077.K,NarrowCurvA1800B1890W47.P077.mask,NarrowCurvA1800B1890W47.P077.coeff,e ▸ NarrowCurvA1800B1890W47.P077.cert⟩

private theorem r078 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P078.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P078.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P078.p = some (stateBox NarrowCurvA1800B1890W47.P078.p) := by
  have e : NarrowCurvA1800B1890W47.P078.R = stateBox NarrowCurvA1800B1890W47.P078.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P078.K,NarrowCurvA1800B1890W47.P078.mask,NarrowCurvA1800B1890W47.P078.coeff,e ▸ NarrowCurvA1800B1890W47.P078.cert⟩

private theorem r079 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P079.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P079.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P079.p = some (stateBox NarrowCurvA1800B1890W47.P079.p) := by
  have e : NarrowCurvA1800B1890W47.P079.R = stateBox NarrowCurvA1800B1890W47.P079.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P079.K,NarrowCurvA1800B1890W47.P079.mask,NarrowCurvA1800B1890W47.P079.coeff,e ▸ NarrowCurvA1800B1890W47.P079.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : NarrowCurvTimeW47 := (⟨3,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some (stateBox p) := by
  fin_cases k <;> cases t
  · exact r060
  · exact r061
  · exact r062
  · exact r063
  · exact r064
  · exact r065
  · exact r066
  · exact r067
  · exact r068
  · exact r069
  · exact r070
  · exact r071
  · exact r072
  · exact r073
  · exact r074
  · exact r075
  · exact r076
  · exact r077
  · exact r078
  · exact r079
#print axioms checked
end MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel03
