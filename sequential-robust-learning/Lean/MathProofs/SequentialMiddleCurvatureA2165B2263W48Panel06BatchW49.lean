import MathProofs.SequentialMiddleScalarA2165B2263W48Midpoint
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P120to123
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P124to127
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P128to131
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P132to135
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P136to139

open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvAssemblyA2165B2263W47.Panel06
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open MiddleScalarA2165B2263W48

private theorem r120 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P120.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P120.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P120.p = some (stateBox MiddleCurvA2165B2263W48.P120.p) := by
  have e : MiddleCurvA2165B2263W48.P120.R = stateBox MiddleCurvA2165B2263W48.P120.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P120.K,MiddleCurvA2165B2263W48.P120.mask,MiddleCurvA2165B2263W48.P120.coeff,e ▸ MiddleCurvA2165B2263W48.P120.cert⟩

private theorem r121 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P121.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P121.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P121.p = some (stateBox MiddleCurvA2165B2263W48.P121.p) := by
  have e : MiddleCurvA2165B2263W48.P121.R = stateBox MiddleCurvA2165B2263W48.P121.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P121.K,MiddleCurvA2165B2263W48.P121.mask,MiddleCurvA2165B2263W48.P121.coeff,e ▸ MiddleCurvA2165B2263W48.P121.cert⟩

private theorem r122 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P122.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P122.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P122.p = some (stateBox MiddleCurvA2165B2263W48.P122.p) := by
  have e : MiddleCurvA2165B2263W48.P122.R = stateBox MiddleCurvA2165B2263W48.P122.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P122.K,MiddleCurvA2165B2263W48.P122.mask,MiddleCurvA2165B2263W48.P122.coeff,e ▸ MiddleCurvA2165B2263W48.P122.cert⟩

private theorem r123 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P123.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P123.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P123.p = some (stateBox MiddleCurvA2165B2263W48.P123.p) := by
  have e : MiddleCurvA2165B2263W48.P123.R = stateBox MiddleCurvA2165B2263W48.P123.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P123.K,MiddleCurvA2165B2263W48.P123.mask,MiddleCurvA2165B2263W48.P123.coeff,e ▸ MiddleCurvA2165B2263W48.P123.cert⟩

private theorem r124 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P124.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P124.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P124.p = some (stateBox MiddleCurvA2165B2263W48.P124.p) := by
  have e : MiddleCurvA2165B2263W48.P124.R = stateBox MiddleCurvA2165B2263W48.P124.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P124.K,MiddleCurvA2165B2263W48.P124.mask,MiddleCurvA2165B2263W48.P124.coeff,e ▸ MiddleCurvA2165B2263W48.P124.cert⟩

private theorem r125 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P125.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P125.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P125.p = some (stateBox MiddleCurvA2165B2263W48.P125.p) := by
  have e : MiddleCurvA2165B2263W48.P125.R = stateBox MiddleCurvA2165B2263W48.P125.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P125.K,MiddleCurvA2165B2263W48.P125.mask,MiddleCurvA2165B2263W48.P125.coeff,e ▸ MiddleCurvA2165B2263W48.P125.cert⟩

private theorem r126 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P126.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P126.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P126.p = some (stateBox MiddleCurvA2165B2263W48.P126.p) := by
  have e : MiddleCurvA2165B2263W48.P126.R = stateBox MiddleCurvA2165B2263W48.P126.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P126.K,MiddleCurvA2165B2263W48.P126.mask,MiddleCurvA2165B2263W48.P126.coeff,e ▸ MiddleCurvA2165B2263W48.P126.cert⟩

private theorem r127 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P127.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P127.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P127.p = some (stateBox MiddleCurvA2165B2263W48.P127.p) := by
  have e : MiddleCurvA2165B2263W48.P127.R = stateBox MiddleCurvA2165B2263W48.P127.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P127.K,MiddleCurvA2165B2263W48.P127.mask,MiddleCurvA2165B2263W48.P127.coeff,e ▸ MiddleCurvA2165B2263W48.P127.cert⟩

private theorem r128 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P128.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P128.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P128.p = some (stateBox MiddleCurvA2165B2263W48.P128.p) := by
  have e : MiddleCurvA2165B2263W48.P128.R = stateBox MiddleCurvA2165B2263W48.P128.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P128.K,MiddleCurvA2165B2263W48.P128.mask,MiddleCurvA2165B2263W48.P128.coeff,e ▸ MiddleCurvA2165B2263W48.P128.cert⟩

private theorem r129 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P129.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P129.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P129.p = some (stateBox MiddleCurvA2165B2263W48.P129.p) := by
  have e : MiddleCurvA2165B2263W48.P129.R = stateBox MiddleCurvA2165B2263W48.P129.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P129.K,MiddleCurvA2165B2263W48.P129.mask,MiddleCurvA2165B2263W48.P129.coeff,e ▸ MiddleCurvA2165B2263W48.P129.cert⟩

private theorem r130 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P130.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P130.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P130.p = some (stateBox MiddleCurvA2165B2263W48.P130.p) := by
  have e : MiddleCurvA2165B2263W48.P130.R = stateBox MiddleCurvA2165B2263W48.P130.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P130.K,MiddleCurvA2165B2263W48.P130.mask,MiddleCurvA2165B2263W48.P130.coeff,e ▸ MiddleCurvA2165B2263W48.P130.cert⟩

private theorem r131 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P131.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P131.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P131.p = some (stateBox MiddleCurvA2165B2263W48.P131.p) := by
  have e : MiddleCurvA2165B2263W48.P131.R = stateBox MiddleCurvA2165B2263W48.P131.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P131.K,MiddleCurvA2165B2263W48.P131.mask,MiddleCurvA2165B2263W48.P131.coeff,e ▸ MiddleCurvA2165B2263W48.P131.cert⟩

private theorem r132 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P132.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P132.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P132.p = some (stateBox MiddleCurvA2165B2263W48.P132.p) := by
  have e : MiddleCurvA2165B2263W48.P132.R = stateBox MiddleCurvA2165B2263W48.P132.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P132.K,MiddleCurvA2165B2263W48.P132.mask,MiddleCurvA2165B2263W48.P132.coeff,e ▸ MiddleCurvA2165B2263W48.P132.cert⟩

private theorem r133 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P133.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P133.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P133.p = some (stateBox MiddleCurvA2165B2263W48.P133.p) := by
  have e : MiddleCurvA2165B2263W48.P133.R = stateBox MiddleCurvA2165B2263W48.P133.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P133.K,MiddleCurvA2165B2263W48.P133.mask,MiddleCurvA2165B2263W48.P133.coeff,e ▸ MiddleCurvA2165B2263W48.P133.cert⟩

private theorem r134 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P134.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P134.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P134.p = some (stateBox MiddleCurvA2165B2263W48.P134.p) := by
  have e : MiddleCurvA2165B2263W48.P134.R = stateBox MiddleCurvA2165B2263W48.P134.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P134.K,MiddleCurvA2165B2263W48.P134.mask,MiddleCurvA2165B2263W48.P134.coeff,e ▸ MiddleCurvA2165B2263W48.P134.cert⟩

private theorem r135 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P135.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P135.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P135.p = some (stateBox MiddleCurvA2165B2263W48.P135.p) := by
  have e : MiddleCurvA2165B2263W48.P135.R = stateBox MiddleCurvA2165B2263W48.P135.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P135.K,MiddleCurvA2165B2263W48.P135.mask,MiddleCurvA2165B2263W48.P135.coeff,e ▸ MiddleCurvA2165B2263W48.P135.cert⟩

private theorem r136 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P136.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P136.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P136.p = some (stateBox MiddleCurvA2165B2263W48.P136.p) := by
  have e : MiddleCurvA2165B2263W48.P136.R = stateBox MiddleCurvA2165B2263W48.P136.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P136.K,MiddleCurvA2165B2263W48.P136.mask,MiddleCurvA2165B2263W48.P136.coeff,e ▸ MiddleCurvA2165B2263W48.P136.cert⟩

private theorem r137 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P137.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P137.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P137.p = some (stateBox MiddleCurvA2165B2263W48.P137.p) := by
  have e : MiddleCurvA2165B2263W48.P137.R = stateBox MiddleCurvA2165B2263W48.P137.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P137.K,MiddleCurvA2165B2263W48.P137.mask,MiddleCurvA2165B2263W48.P137.coeff,e ▸ MiddleCurvA2165B2263W48.P137.cert⟩

private theorem r138 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P138.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P138.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P138.p = some (stateBox MiddleCurvA2165B2263W48.P138.p) := by
  have e : MiddleCurvA2165B2263W48.P138.R = stateBox MiddleCurvA2165B2263W48.P138.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P138.K,MiddleCurvA2165B2263W48.P138.mask,MiddleCurvA2165B2263W48.P138.coeff,e ▸ MiddleCurvA2165B2263W48.P138.cert⟩

private theorem r139 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P139.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P139.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P139.p = some (stateBox MiddleCurvA2165B2263W48.P139.p) := by
  have e : MiddleCurvA2165B2263W48.P139.R = stateBox MiddleCurvA2165B2263W48.P139.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P139.K,MiddleCurvA2165B2263W48.P139.mask,MiddleCurvA2165B2263W48.P139.coeff,e ▸ MiddleCurvA2165B2263W48.P139.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : MiddleCurvTimeW48 := (⟨6,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some (stateBox p) := by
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
end MathProofs.SequentialRobustLearning.MiddleCurvAssemblyA2165B2263W47.Panel06
