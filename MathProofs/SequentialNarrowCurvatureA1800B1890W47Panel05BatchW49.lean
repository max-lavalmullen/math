import MathProofs.SequentialNarrowScalarA1800B1890W47Midpoint
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P100to103
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P104to107
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P108to111
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P112to115
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P116to119

open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel05
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open NarrowScalarA1800B1890W47

private theorem r100 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P100.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P100.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P100.p = some (stateBox NarrowCurvA1800B1890W47.P100.p) := by
  have e : NarrowCurvA1800B1890W47.P100.R = stateBox NarrowCurvA1800B1890W47.P100.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P100.K,NarrowCurvA1800B1890W47.P100.mask,NarrowCurvA1800B1890W47.P100.coeff,e ▸ NarrowCurvA1800B1890W47.P100.cert⟩

private theorem r101 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P101.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P101.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P101.p = some (stateBox NarrowCurvA1800B1890W47.P101.p) := by
  have e : NarrowCurvA1800B1890W47.P101.R = stateBox NarrowCurvA1800B1890W47.P101.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P101.K,NarrowCurvA1800B1890W47.P101.mask,NarrowCurvA1800B1890W47.P101.coeff,e ▸ NarrowCurvA1800B1890W47.P101.cert⟩

private theorem r102 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P102.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P102.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P102.p = some (stateBox NarrowCurvA1800B1890W47.P102.p) := by
  have e : NarrowCurvA1800B1890W47.P102.R = stateBox NarrowCurvA1800B1890W47.P102.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P102.K,NarrowCurvA1800B1890W47.P102.mask,NarrowCurvA1800B1890W47.P102.coeff,e ▸ NarrowCurvA1800B1890W47.P102.cert⟩

private theorem r103 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P103.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P103.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P103.p = some (stateBox NarrowCurvA1800B1890W47.P103.p) := by
  have e : NarrowCurvA1800B1890W47.P103.R = stateBox NarrowCurvA1800B1890W47.P103.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P103.K,NarrowCurvA1800B1890W47.P103.mask,NarrowCurvA1800B1890W47.P103.coeff,e ▸ NarrowCurvA1800B1890W47.P103.cert⟩

private theorem r104 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P104.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P104.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P104.p = some (stateBox NarrowCurvA1800B1890W47.P104.p) := by
  have e : NarrowCurvA1800B1890W47.P104.R = stateBox NarrowCurvA1800B1890W47.P104.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P104.K,NarrowCurvA1800B1890W47.P104.mask,NarrowCurvA1800B1890W47.P104.coeff,e ▸ NarrowCurvA1800B1890W47.P104.cert⟩

private theorem r105 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P105.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P105.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P105.p = some (stateBox NarrowCurvA1800B1890W47.P105.p) := by
  have e : NarrowCurvA1800B1890W47.P105.R = stateBox NarrowCurvA1800B1890W47.P105.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P105.K,NarrowCurvA1800B1890W47.P105.mask,NarrowCurvA1800B1890W47.P105.coeff,e ▸ NarrowCurvA1800B1890W47.P105.cert⟩

private theorem r106 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P106.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P106.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P106.p = some (stateBox NarrowCurvA1800B1890W47.P106.p) := by
  have e : NarrowCurvA1800B1890W47.P106.R = stateBox NarrowCurvA1800B1890W47.P106.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P106.K,NarrowCurvA1800B1890W47.P106.mask,NarrowCurvA1800B1890W47.P106.coeff,e ▸ NarrowCurvA1800B1890W47.P106.cert⟩

private theorem r107 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P107.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P107.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P107.p = some (stateBox NarrowCurvA1800B1890W47.P107.p) := by
  have e : NarrowCurvA1800B1890W47.P107.R = stateBox NarrowCurvA1800B1890W47.P107.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P107.K,NarrowCurvA1800B1890W47.P107.mask,NarrowCurvA1800B1890W47.P107.coeff,e ▸ NarrowCurvA1800B1890W47.P107.cert⟩

private theorem r108 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P108.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P108.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P108.p = some (stateBox NarrowCurvA1800B1890W47.P108.p) := by
  have e : NarrowCurvA1800B1890W47.P108.R = stateBox NarrowCurvA1800B1890W47.P108.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P108.K,NarrowCurvA1800B1890W47.P108.mask,NarrowCurvA1800B1890W47.P108.coeff,e ▸ NarrowCurvA1800B1890W47.P108.cert⟩

private theorem r109 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P109.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P109.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P109.p = some (stateBox NarrowCurvA1800B1890W47.P109.p) := by
  have e : NarrowCurvA1800B1890W47.P109.R = stateBox NarrowCurvA1800B1890W47.P109.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P109.K,NarrowCurvA1800B1890W47.P109.mask,NarrowCurvA1800B1890W47.P109.coeff,e ▸ NarrowCurvA1800B1890W47.P109.cert⟩

private theorem r110 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P110.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P110.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P110.p = some (stateBox NarrowCurvA1800B1890W47.P110.p) := by
  have e : NarrowCurvA1800B1890W47.P110.R = stateBox NarrowCurvA1800B1890W47.P110.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P110.K,NarrowCurvA1800B1890W47.P110.mask,NarrowCurvA1800B1890W47.P110.coeff,e ▸ NarrowCurvA1800B1890W47.P110.cert⟩

private theorem r111 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P111.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P111.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P111.p = some (stateBox NarrowCurvA1800B1890W47.P111.p) := by
  have e : NarrowCurvA1800B1890W47.P111.R = stateBox NarrowCurvA1800B1890W47.P111.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P111.K,NarrowCurvA1800B1890W47.P111.mask,NarrowCurvA1800B1890W47.P111.coeff,e ▸ NarrowCurvA1800B1890W47.P111.cert⟩

private theorem r112 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P112.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P112.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P112.p = some (stateBox NarrowCurvA1800B1890W47.P112.p) := by
  have e : NarrowCurvA1800B1890W47.P112.R = stateBox NarrowCurvA1800B1890W47.P112.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P112.K,NarrowCurvA1800B1890W47.P112.mask,NarrowCurvA1800B1890W47.P112.coeff,e ▸ NarrowCurvA1800B1890W47.P112.cert⟩

private theorem r113 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P113.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P113.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P113.p = some (stateBox NarrowCurvA1800B1890W47.P113.p) := by
  have e : NarrowCurvA1800B1890W47.P113.R = stateBox NarrowCurvA1800B1890W47.P113.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P113.K,NarrowCurvA1800B1890W47.P113.mask,NarrowCurvA1800B1890W47.P113.coeff,e ▸ NarrowCurvA1800B1890W47.P113.cert⟩

private theorem r114 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P114.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P114.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P114.p = some (stateBox NarrowCurvA1800B1890W47.P114.p) := by
  have e : NarrowCurvA1800B1890W47.P114.R = stateBox NarrowCurvA1800B1890W47.P114.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P114.K,NarrowCurvA1800B1890W47.P114.mask,NarrowCurvA1800B1890W47.P114.coeff,e ▸ NarrowCurvA1800B1890W47.P114.cert⟩

private theorem r115 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P115.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P115.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P115.p = some (stateBox NarrowCurvA1800B1890W47.P115.p) := by
  have e : NarrowCurvA1800B1890W47.P115.R = stateBox NarrowCurvA1800B1890W47.P115.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P115.K,NarrowCurvA1800B1890W47.P115.mask,NarrowCurvA1800B1890W47.P115.coeff,e ▸ NarrowCurvA1800B1890W47.P115.cert⟩

private theorem r116 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P116.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P116.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P116.p = some (stateBox NarrowCurvA1800B1890W47.P116.p) := by
  have e : NarrowCurvA1800B1890W47.P116.R = stateBox NarrowCurvA1800B1890W47.P116.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P116.K,NarrowCurvA1800B1890W47.P116.mask,NarrowCurvA1800B1890W47.P116.coeff,e ▸ NarrowCurvA1800B1890W47.P116.cert⟩

private theorem r117 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P117.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P117.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P117.p = some (stateBox NarrowCurvA1800B1890W47.P117.p) := by
  have e : NarrowCurvA1800B1890W47.P117.R = stateBox NarrowCurvA1800B1890W47.P117.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P117.K,NarrowCurvA1800B1890W47.P117.mask,NarrowCurvA1800B1890W47.P117.coeff,e ▸ NarrowCurvA1800B1890W47.P117.cert⟩

private theorem r118 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P118.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P118.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P118.p = some (stateBox NarrowCurvA1800B1890W47.P118.p) := by
  have e : NarrowCurvA1800B1890W47.P118.R = stateBox NarrowCurvA1800B1890W47.P118.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P118.K,NarrowCurvA1800B1890W47.P118.mask,NarrowCurvA1800B1890W47.P118.coeff,e ▸ NarrowCurvA1800B1890W47.P118.cert⟩

private theorem r119 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P119.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P119.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P119.p = some (stateBox NarrowCurvA1800B1890W47.P119.p) := by
  have e : NarrowCurvA1800B1890W47.P119.R = stateBox NarrowCurvA1800B1890W47.P119.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P119.K,NarrowCurvA1800B1890W47.P119.mask,NarrowCurvA1800B1890W47.P119.coeff,e ▸ NarrowCurvA1800B1890W47.P119.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : NarrowCurvTimeW47 := (⟨5,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some (stateBox p) := by
  fin_cases k <;> cases t
  · exact r100
  · exact r101
  · exact r102
  · exact r103
  · exact r104
  · exact r105
  · exact r106
  · exact r107
  · exact r108
  · exact r109
  · exact r110
  · exact r111
  · exact r112
  · exact r113
  · exact r114
  · exact r115
  · exact r116
  · exact r117
  · exact r118
  · exact r119
#print axioms checked
end MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel05
