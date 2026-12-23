import MathProofs.SequentialNarrowScalarA1800B1890W47Midpoint
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P120to123
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P124to127
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P128to131
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P132to135
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P136to139

open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel06
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open NarrowScalarA1800B1890W47

private theorem r120 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P120.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P120.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P120.p = some (stateBox NarrowCurvA1800B1890W47.P120.p) := by
  have e : NarrowCurvA1800B1890W47.P120.R = stateBox NarrowCurvA1800B1890W47.P120.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P120.K,NarrowCurvA1800B1890W47.P120.mask,NarrowCurvA1800B1890W47.P120.coeff,e ▸ NarrowCurvA1800B1890W47.P120.cert⟩

private theorem r121 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P121.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P121.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P121.p = some (stateBox NarrowCurvA1800B1890W47.P121.p) := by
  have e : NarrowCurvA1800B1890W47.P121.R = stateBox NarrowCurvA1800B1890W47.P121.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P121.K,NarrowCurvA1800B1890W47.P121.mask,NarrowCurvA1800B1890W47.P121.coeff,e ▸ NarrowCurvA1800B1890W47.P121.cert⟩

private theorem r122 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P122.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P122.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P122.p = some (stateBox NarrowCurvA1800B1890W47.P122.p) := by
  have e : NarrowCurvA1800B1890W47.P122.R = stateBox NarrowCurvA1800B1890W47.P122.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P122.K,NarrowCurvA1800B1890W47.P122.mask,NarrowCurvA1800B1890W47.P122.coeff,e ▸ NarrowCurvA1800B1890W47.P122.cert⟩

private theorem r123 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P123.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P123.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P123.p = some (stateBox NarrowCurvA1800B1890W47.P123.p) := by
  have e : NarrowCurvA1800B1890W47.P123.R = stateBox NarrowCurvA1800B1890W47.P123.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P123.K,NarrowCurvA1800B1890W47.P123.mask,NarrowCurvA1800B1890W47.P123.coeff,e ▸ NarrowCurvA1800B1890W47.P123.cert⟩

private theorem r124 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P124.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P124.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P124.p = some (stateBox NarrowCurvA1800B1890W47.P124.p) := by
  have e : NarrowCurvA1800B1890W47.P124.R = stateBox NarrowCurvA1800B1890W47.P124.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P124.K,NarrowCurvA1800B1890W47.P124.mask,NarrowCurvA1800B1890W47.P124.coeff,e ▸ NarrowCurvA1800B1890W47.P124.cert⟩

private theorem r125 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P125.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P125.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P125.p = some (stateBox NarrowCurvA1800B1890W47.P125.p) := by
  have e : NarrowCurvA1800B1890W47.P125.R = stateBox NarrowCurvA1800B1890W47.P125.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P125.K,NarrowCurvA1800B1890W47.P125.mask,NarrowCurvA1800B1890W47.P125.coeff,e ▸ NarrowCurvA1800B1890W47.P125.cert⟩

private theorem r126 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P126.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P126.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P126.p = some (stateBox NarrowCurvA1800B1890W47.P126.p) := by
  have e : NarrowCurvA1800B1890W47.P126.R = stateBox NarrowCurvA1800B1890W47.P126.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P126.K,NarrowCurvA1800B1890W47.P126.mask,NarrowCurvA1800B1890W47.P126.coeff,e ▸ NarrowCurvA1800B1890W47.P126.cert⟩

private theorem r127 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P127.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P127.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P127.p = some (stateBox NarrowCurvA1800B1890W47.P127.p) := by
  have e : NarrowCurvA1800B1890W47.P127.R = stateBox NarrowCurvA1800B1890W47.P127.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P127.K,NarrowCurvA1800B1890W47.P127.mask,NarrowCurvA1800B1890W47.P127.coeff,e ▸ NarrowCurvA1800B1890W47.P127.cert⟩

private theorem r128 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P128.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P128.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P128.p = some (stateBox NarrowCurvA1800B1890W47.P128.p) := by
  have e : NarrowCurvA1800B1890W47.P128.R = stateBox NarrowCurvA1800B1890W47.P128.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P128.K,NarrowCurvA1800B1890W47.P128.mask,NarrowCurvA1800B1890W47.P128.coeff,e ▸ NarrowCurvA1800B1890W47.P128.cert⟩

private theorem r129 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P129.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P129.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P129.p = some (stateBox NarrowCurvA1800B1890W47.P129.p) := by
  have e : NarrowCurvA1800B1890W47.P129.R = stateBox NarrowCurvA1800B1890W47.P129.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P129.K,NarrowCurvA1800B1890W47.P129.mask,NarrowCurvA1800B1890W47.P129.coeff,e ▸ NarrowCurvA1800B1890W47.P129.cert⟩

private theorem r130 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P130.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P130.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P130.p = some (stateBox NarrowCurvA1800B1890W47.P130.p) := by
  have e : NarrowCurvA1800B1890W47.P130.R = stateBox NarrowCurvA1800B1890W47.P130.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P130.K,NarrowCurvA1800B1890W47.P130.mask,NarrowCurvA1800B1890W47.P130.coeff,e ▸ NarrowCurvA1800B1890W47.P130.cert⟩

private theorem r131 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P131.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P131.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P131.p = some (stateBox NarrowCurvA1800B1890W47.P131.p) := by
  have e : NarrowCurvA1800B1890W47.P131.R = stateBox NarrowCurvA1800B1890W47.P131.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P131.K,NarrowCurvA1800B1890W47.P131.mask,NarrowCurvA1800B1890W47.P131.coeff,e ▸ NarrowCurvA1800B1890W47.P131.cert⟩

private theorem r132 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P132.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P132.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P132.p = some (stateBox NarrowCurvA1800B1890W47.P132.p) := by
  have e : NarrowCurvA1800B1890W47.P132.R = stateBox NarrowCurvA1800B1890W47.P132.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P132.K,NarrowCurvA1800B1890W47.P132.mask,NarrowCurvA1800B1890W47.P132.coeff,e ▸ NarrowCurvA1800B1890W47.P132.cert⟩

private theorem r133 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P133.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P133.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P133.p = some (stateBox NarrowCurvA1800B1890W47.P133.p) := by
  have e : NarrowCurvA1800B1890W47.P133.R = stateBox NarrowCurvA1800B1890W47.P133.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P133.K,NarrowCurvA1800B1890W47.P133.mask,NarrowCurvA1800B1890W47.P133.coeff,e ▸ NarrowCurvA1800B1890W47.P133.cert⟩

private theorem r134 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P134.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P134.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P134.p = some (stateBox NarrowCurvA1800B1890W47.P134.p) := by
  have e : NarrowCurvA1800B1890W47.P134.R = stateBox NarrowCurvA1800B1890W47.P134.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P134.K,NarrowCurvA1800B1890W47.P134.mask,NarrowCurvA1800B1890W47.P134.coeff,e ▸ NarrowCurvA1800B1890W47.P134.cert⟩

private theorem r135 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P135.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P135.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P135.p = some (stateBox NarrowCurvA1800B1890W47.P135.p) := by
  have e : NarrowCurvA1800B1890W47.P135.R = stateBox NarrowCurvA1800B1890W47.P135.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P135.K,NarrowCurvA1800B1890W47.P135.mask,NarrowCurvA1800B1890W47.P135.coeff,e ▸ NarrowCurvA1800B1890W47.P135.cert⟩

private theorem r136 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P136.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P136.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P136.p = some (stateBox NarrowCurvA1800B1890W47.P136.p) := by
  have e : NarrowCurvA1800B1890W47.P136.R = stateBox NarrowCurvA1800B1890W47.P136.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P136.K,NarrowCurvA1800B1890W47.P136.mask,NarrowCurvA1800B1890W47.P136.coeff,e ▸ NarrowCurvA1800B1890W47.P136.cert⟩

private theorem r137 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P137.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P137.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P137.p = some (stateBox NarrowCurvA1800B1890W47.P137.p) := by
  have e : NarrowCurvA1800B1890W47.P137.R = stateBox NarrowCurvA1800B1890W47.P137.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P137.K,NarrowCurvA1800B1890W47.P137.mask,NarrowCurvA1800B1890W47.P137.coeff,e ▸ NarrowCurvA1800B1890W47.P137.cert⟩

private theorem r138 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P138.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P138.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P138.p = some (stateBox NarrowCurvA1800B1890W47.P138.p) := by
  have e : NarrowCurvA1800B1890W47.P138.R = stateBox NarrowCurvA1800B1890W47.P138.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P138.K,NarrowCurvA1800B1890W47.P138.mask,NarrowCurvA1800B1890W47.P138.coeff,e ▸ NarrowCurvA1800B1890W47.P138.cert⟩

private theorem r139 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P139.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P139.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P139.p = some (stateBox NarrowCurvA1800B1890W47.P139.p) := by
  have e : NarrowCurvA1800B1890W47.P139.R = stateBox NarrowCurvA1800B1890W47.P139.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P139.K,NarrowCurvA1800B1890W47.P139.mask,NarrowCurvA1800B1890W47.P139.coeff,e ▸ NarrowCurvA1800B1890W47.P139.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : NarrowCurvTimeW47 := (⟨6,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some (stateBox p) := by
  fin_cases k <;> cases t
  · exact r120
  · exact r121
  · exact r122
  · exact r123
  · exact r124
  · exact r125
  · exact r126
  · exact r127
  · exact r128
  · exact r129
  · exact r130
  · exact r131
  · exact r132
  · exact r133
  · exact r134
  · exact r135
  · exact r136
  · exact r137
  · exact r138
  · exact r139
#print axioms checked
end MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel06
