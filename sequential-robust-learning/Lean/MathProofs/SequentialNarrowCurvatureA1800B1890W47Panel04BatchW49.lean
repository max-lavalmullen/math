import MathProofs.SequentialNarrowScalarA1800B1890W47Midpoint
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P080to083
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P084to087
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P088to091
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P092to095
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P096to099

open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel04
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open NarrowScalarA1800B1890W47

private theorem r080 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P080.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P080.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P080.p = some (stateBox NarrowCurvA1800B1890W47.P080.p) := by
  have e : NarrowCurvA1800B1890W47.P080.R = stateBox NarrowCurvA1800B1890W47.P080.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P080.K,NarrowCurvA1800B1890W47.P080.mask,NarrowCurvA1800B1890W47.P080.coeff,e ▸ NarrowCurvA1800B1890W47.P080.cert⟩

private theorem r081 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P081.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P081.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P081.p = some (stateBox NarrowCurvA1800B1890W47.P081.p) := by
  have e : NarrowCurvA1800B1890W47.P081.R = stateBox NarrowCurvA1800B1890W47.P081.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P081.K,NarrowCurvA1800B1890W47.P081.mask,NarrowCurvA1800B1890W47.P081.coeff,e ▸ NarrowCurvA1800B1890W47.P081.cert⟩

private theorem r082 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P082.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P082.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P082.p = some (stateBox NarrowCurvA1800B1890W47.P082.p) := by
  have e : NarrowCurvA1800B1890W47.P082.R = stateBox NarrowCurvA1800B1890W47.P082.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P082.K,NarrowCurvA1800B1890W47.P082.mask,NarrowCurvA1800B1890W47.P082.coeff,e ▸ NarrowCurvA1800B1890W47.P082.cert⟩

private theorem r083 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P083.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P083.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P083.p = some (stateBox NarrowCurvA1800B1890W47.P083.p) := by
  have e : NarrowCurvA1800B1890W47.P083.R = stateBox NarrowCurvA1800B1890W47.P083.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P083.K,NarrowCurvA1800B1890W47.P083.mask,NarrowCurvA1800B1890W47.P083.coeff,e ▸ NarrowCurvA1800B1890W47.P083.cert⟩

private theorem r084 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P084.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P084.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P084.p = some (stateBox NarrowCurvA1800B1890W47.P084.p) := by
  have e : NarrowCurvA1800B1890W47.P084.R = stateBox NarrowCurvA1800B1890W47.P084.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P084.K,NarrowCurvA1800B1890W47.P084.mask,NarrowCurvA1800B1890W47.P084.coeff,e ▸ NarrowCurvA1800B1890W47.P084.cert⟩

private theorem r085 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P085.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P085.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P085.p = some (stateBox NarrowCurvA1800B1890W47.P085.p) := by
  have e : NarrowCurvA1800B1890W47.P085.R = stateBox NarrowCurvA1800B1890W47.P085.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P085.K,NarrowCurvA1800B1890W47.P085.mask,NarrowCurvA1800B1890W47.P085.coeff,e ▸ NarrowCurvA1800B1890W47.P085.cert⟩

private theorem r086 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P086.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P086.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P086.p = some (stateBox NarrowCurvA1800B1890W47.P086.p) := by
  have e : NarrowCurvA1800B1890W47.P086.R = stateBox NarrowCurvA1800B1890W47.P086.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P086.K,NarrowCurvA1800B1890W47.P086.mask,NarrowCurvA1800B1890W47.P086.coeff,e ▸ NarrowCurvA1800B1890W47.P086.cert⟩

private theorem r087 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P087.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P087.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P087.p = some (stateBox NarrowCurvA1800B1890W47.P087.p) := by
  have e : NarrowCurvA1800B1890W47.P087.R = stateBox NarrowCurvA1800B1890W47.P087.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P087.K,NarrowCurvA1800B1890W47.P087.mask,NarrowCurvA1800B1890W47.P087.coeff,e ▸ NarrowCurvA1800B1890W47.P087.cert⟩

private theorem r088 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P088.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P088.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P088.p = some (stateBox NarrowCurvA1800B1890W47.P088.p) := by
  have e : NarrowCurvA1800B1890W47.P088.R = stateBox NarrowCurvA1800B1890W47.P088.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P088.K,NarrowCurvA1800B1890W47.P088.mask,NarrowCurvA1800B1890W47.P088.coeff,e ▸ NarrowCurvA1800B1890W47.P088.cert⟩

private theorem r089 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P089.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P089.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P089.p = some (stateBox NarrowCurvA1800B1890W47.P089.p) := by
  have e : NarrowCurvA1800B1890W47.P089.R = stateBox NarrowCurvA1800B1890W47.P089.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P089.K,NarrowCurvA1800B1890W47.P089.mask,NarrowCurvA1800B1890W47.P089.coeff,e ▸ NarrowCurvA1800B1890W47.P089.cert⟩

private theorem r090 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P090.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P090.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P090.p = some (stateBox NarrowCurvA1800B1890W47.P090.p) := by
  have e : NarrowCurvA1800B1890W47.P090.R = stateBox NarrowCurvA1800B1890W47.P090.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P090.K,NarrowCurvA1800B1890W47.P090.mask,NarrowCurvA1800B1890W47.P090.coeff,e ▸ NarrowCurvA1800B1890W47.P090.cert⟩

private theorem r091 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P091.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P091.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P091.p = some (stateBox NarrowCurvA1800B1890W47.P091.p) := by
  have e : NarrowCurvA1800B1890W47.P091.R = stateBox NarrowCurvA1800B1890W47.P091.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P091.K,NarrowCurvA1800B1890W47.P091.mask,NarrowCurvA1800B1890W47.P091.coeff,e ▸ NarrowCurvA1800B1890W47.P091.cert⟩

private theorem r092 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P092.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P092.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P092.p = some (stateBox NarrowCurvA1800B1890W47.P092.p) := by
  have e : NarrowCurvA1800B1890W47.P092.R = stateBox NarrowCurvA1800B1890W47.P092.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P092.K,NarrowCurvA1800B1890W47.P092.mask,NarrowCurvA1800B1890W47.P092.coeff,e ▸ NarrowCurvA1800B1890W47.P092.cert⟩

private theorem r093 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P093.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P093.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P093.p = some (stateBox NarrowCurvA1800B1890W47.P093.p) := by
  have e : NarrowCurvA1800B1890W47.P093.R = stateBox NarrowCurvA1800B1890W47.P093.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P093.K,NarrowCurvA1800B1890W47.P093.mask,NarrowCurvA1800B1890W47.P093.coeff,e ▸ NarrowCurvA1800B1890W47.P093.cert⟩

private theorem r094 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P094.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P094.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P094.p = some (stateBox NarrowCurvA1800B1890W47.P094.p) := by
  have e : NarrowCurvA1800B1890W47.P094.R = stateBox NarrowCurvA1800B1890W47.P094.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P094.K,NarrowCurvA1800B1890W47.P094.mask,NarrowCurvA1800B1890W47.P094.coeff,e ▸ NarrowCurvA1800B1890W47.P094.cert⟩

private theorem r095 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P095.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P095.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P095.p = some (stateBox NarrowCurvA1800B1890W47.P095.p) := by
  have e : NarrowCurvA1800B1890W47.P095.R = stateBox NarrowCurvA1800B1890W47.P095.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P095.K,NarrowCurvA1800B1890W47.P095.mask,NarrowCurvA1800B1890W47.P095.coeff,e ▸ NarrowCurvA1800B1890W47.P095.cert⟩

private theorem r096 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P096.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P096.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P096.p = some (stateBox NarrowCurvA1800B1890W47.P096.p) := by
  have e : NarrowCurvA1800B1890W47.P096.R = stateBox NarrowCurvA1800B1890W47.P096.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P096.K,NarrowCurvA1800B1890W47.P096.mask,NarrowCurvA1800B1890W47.P096.coeff,e ▸ NarrowCurvA1800B1890W47.P096.cert⟩

private theorem r097 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P097.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P097.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P097.p = some (stateBox NarrowCurvA1800B1890W47.P097.p) := by
  have e : NarrowCurvA1800B1890W47.P097.R = stateBox NarrowCurvA1800B1890W47.P097.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P097.K,NarrowCurvA1800B1890W47.P097.mask,NarrowCurvA1800B1890W47.P097.coeff,e ▸ NarrowCurvA1800B1890W47.P097.cert⟩

private theorem r098 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P098.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P098.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P098.p = some (stateBox NarrowCurvA1800B1890W47.P098.p) := by
  have e : NarrowCurvA1800B1890W47.P098.R = stateBox NarrowCurvA1800B1890W47.P098.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P098.K,NarrowCurvA1800B1890W47.P098.mask,NarrowCurvA1800B1890W47.P098.coeff,e ▸ NarrowCurvA1800B1890W47.P098.cert⟩

private theorem r099 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P099.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P099.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P099.p = some (stateBox NarrowCurvA1800B1890W47.P099.p) := by
  have e : NarrowCurvA1800B1890W47.P099.R = stateBox NarrowCurvA1800B1890W47.P099.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P099.K,NarrowCurvA1800B1890W47.P099.mask,NarrowCurvA1800B1890W47.P099.coeff,e ▸ NarrowCurvA1800B1890W47.P099.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : NarrowCurvTimeW47 := (⟨4,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some (stateBox p) := by
  fin_cases k <;> cases t
  · exact r080
  · exact r081
  · exact r082
  · exact r083
  · exact r084
  · exact r085
  · exact r086
  · exact r087
  · exact r088
  · exact r089
  · exact r090
  · exact r091
  · exact r092
  · exact r093
  · exact r094
  · exact r095
  · exact r096
  · exact r097
  · exact r098
  · exact r099
#print axioms checked
end MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel04
