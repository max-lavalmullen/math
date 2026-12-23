import MathProofs.SequentialNarrowScalarA1800B1890W47Midpoint
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P160to163
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P164to167
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P168to171
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P172to175
import MathProofs.SequentialNarrowCurvatureA1800B1890W47BatchW49P176to179

open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel08
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open NarrowScalarA1800B1890W47

private theorem r160 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P160.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P160.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P160.p = some (stateBox NarrowCurvA1800B1890W47.P160.p) := by
  have e : NarrowCurvA1800B1890W47.P160.R = stateBox NarrowCurvA1800B1890W47.P160.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P160.K,NarrowCurvA1800B1890W47.P160.mask,NarrowCurvA1800B1890W47.P160.coeff,e ▸ NarrowCurvA1800B1890W47.P160.cert⟩

private theorem r161 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P161.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P161.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P161.p = some (stateBox NarrowCurvA1800B1890W47.P161.p) := by
  have e : NarrowCurvA1800B1890W47.P161.R = stateBox NarrowCurvA1800B1890W47.P161.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P161.K,NarrowCurvA1800B1890W47.P161.mask,NarrowCurvA1800B1890W47.P161.coeff,e ▸ NarrowCurvA1800B1890W47.P161.cert⟩

private theorem r162 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P162.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P162.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P162.p = some (stateBox NarrowCurvA1800B1890W47.P162.p) := by
  have e : NarrowCurvA1800B1890W47.P162.R = stateBox NarrowCurvA1800B1890W47.P162.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P162.K,NarrowCurvA1800B1890W47.P162.mask,NarrowCurvA1800B1890W47.P162.coeff,e ▸ NarrowCurvA1800B1890W47.P162.cert⟩

private theorem r163 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P163.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P163.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P163.p = some (stateBox NarrowCurvA1800B1890W47.P163.p) := by
  have e : NarrowCurvA1800B1890W47.P163.R = stateBox NarrowCurvA1800B1890W47.P163.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P163.K,NarrowCurvA1800B1890W47.P163.mask,NarrowCurvA1800B1890W47.P163.coeff,e ▸ NarrowCurvA1800B1890W47.P163.cert⟩

private theorem r164 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P164.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P164.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P164.p = some (stateBox NarrowCurvA1800B1890W47.P164.p) := by
  have e : NarrowCurvA1800B1890W47.P164.R = stateBox NarrowCurvA1800B1890W47.P164.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P164.K,NarrowCurvA1800B1890W47.P164.mask,NarrowCurvA1800B1890W47.P164.coeff,e ▸ NarrowCurvA1800B1890W47.P164.cert⟩

private theorem r165 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P165.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P165.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P165.p = some (stateBox NarrowCurvA1800B1890W47.P165.p) := by
  have e : NarrowCurvA1800B1890W47.P165.R = stateBox NarrowCurvA1800B1890W47.P165.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P165.K,NarrowCurvA1800B1890W47.P165.mask,NarrowCurvA1800B1890W47.P165.coeff,e ▸ NarrowCurvA1800B1890W47.P165.cert⟩

private theorem r166 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P166.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P166.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P166.p = some (stateBox NarrowCurvA1800B1890W47.P166.p) := by
  have e : NarrowCurvA1800B1890W47.P166.R = stateBox NarrowCurvA1800B1890W47.P166.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P166.K,NarrowCurvA1800B1890W47.P166.mask,NarrowCurvA1800B1890W47.P166.coeff,e ▸ NarrowCurvA1800B1890W47.P166.cert⟩

private theorem r167 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P167.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P167.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P167.p = some (stateBox NarrowCurvA1800B1890W47.P167.p) := by
  have e : NarrowCurvA1800B1890W47.P167.R = stateBox NarrowCurvA1800B1890W47.P167.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P167.K,NarrowCurvA1800B1890W47.P167.mask,NarrowCurvA1800B1890W47.P167.coeff,e ▸ NarrowCurvA1800B1890W47.P167.cert⟩

private theorem r168 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P168.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P168.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P168.p = some (stateBox NarrowCurvA1800B1890W47.P168.p) := by
  have e : NarrowCurvA1800B1890W47.P168.R = stateBox NarrowCurvA1800B1890W47.P168.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P168.K,NarrowCurvA1800B1890W47.P168.mask,NarrowCurvA1800B1890W47.P168.coeff,e ▸ NarrowCurvA1800B1890W47.P168.cert⟩

private theorem r169 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P169.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P169.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P169.p = some (stateBox NarrowCurvA1800B1890W47.P169.p) := by
  have e : NarrowCurvA1800B1890W47.P169.R = stateBox NarrowCurvA1800B1890W47.P169.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P169.K,NarrowCurvA1800B1890W47.P169.mask,NarrowCurvA1800B1890W47.P169.coeff,e ▸ NarrowCurvA1800B1890W47.P169.cert⟩

private theorem r170 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P170.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P170.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P170.p = some (stateBox NarrowCurvA1800B1890W47.P170.p) := by
  have e : NarrowCurvA1800B1890W47.P170.R = stateBox NarrowCurvA1800B1890W47.P170.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P170.K,NarrowCurvA1800B1890W47.P170.mask,NarrowCurvA1800B1890W47.P170.coeff,e ▸ NarrowCurvA1800B1890W47.P170.cert⟩

private theorem r171 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P171.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P171.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P171.p = some (stateBox NarrowCurvA1800B1890W47.P171.p) := by
  have e : NarrowCurvA1800B1890W47.P171.R = stateBox NarrowCurvA1800B1890W47.P171.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P171.K,NarrowCurvA1800B1890W47.P171.mask,NarrowCurvA1800B1890W47.P171.coeff,e ▸ NarrowCurvA1800B1890W47.P171.cert⟩

private theorem r172 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P172.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P172.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P172.p = some (stateBox NarrowCurvA1800B1890W47.P172.p) := by
  have e : NarrowCurvA1800B1890W47.P172.R = stateBox NarrowCurvA1800B1890W47.P172.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P172.K,NarrowCurvA1800B1890W47.P172.mask,NarrowCurvA1800B1890W47.P172.coeff,e ▸ NarrowCurvA1800B1890W47.P172.cert⟩

private theorem r173 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P173.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P173.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P173.p = some (stateBox NarrowCurvA1800B1890W47.P173.p) := by
  have e : NarrowCurvA1800B1890W47.P173.R = stateBox NarrowCurvA1800B1890W47.P173.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P173.K,NarrowCurvA1800B1890W47.P173.mask,NarrowCurvA1800B1890W47.P173.coeff,e ▸ NarrowCurvA1800B1890W47.P173.cert⟩

private theorem r174 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P174.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P174.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P174.p = some (stateBox NarrowCurvA1800B1890W47.P174.p) := by
  have e : NarrowCurvA1800B1890W47.P174.R = stateBox NarrowCurvA1800B1890W47.P174.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P174.K,NarrowCurvA1800B1890W47.P174.mask,NarrowCurvA1800B1890W47.P174.coeff,e ▸ NarrowCurvA1800B1890W47.P174.cert⟩

private theorem r175 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P175.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P175.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P175.p = some (stateBox NarrowCurvA1800B1890W47.P175.p) := by
  have e : NarrowCurvA1800B1890W47.P175.R = stateBox NarrowCurvA1800B1890W47.P175.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P175.K,NarrowCurvA1800B1890W47.P175.mask,NarrowCurvA1800B1890W47.P175.coeff,e ▸ NarrowCurvA1800B1890W47.P175.cert⟩

private theorem r176 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P176.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P176.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P176.p = some (stateBox NarrowCurvA1800B1890W47.P176.p) := by
  have e : NarrowCurvA1800B1890W47.P176.R = stateBox NarrowCurvA1800B1890W47.P176.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P176.K,NarrowCurvA1800B1890W47.P176.mask,NarrowCurvA1800B1890W47.P176.coeff,e ▸ NarrowCurvA1800B1890W47.P176.cert⟩

private theorem r177 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P177.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P177.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P177.p = some (stateBox NarrowCurvA1800B1890W47.P177.p) := by
  have e : NarrowCurvA1800B1890W47.P177.R = stateBox NarrowCurvA1800B1890W47.P177.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P177.K,NarrowCurvA1800B1890W47.P177.mask,NarrowCurvA1800B1890W47.P177.coeff,e ▸ NarrowCurvA1800B1890W47.P177.cert⟩

private theorem r178 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P178.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P178.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P178.p = some (stateBox NarrowCurvA1800B1890W47.P178.p) := by
  have e : NarrowCurvA1800B1890W47.P178.R = stateBox NarrowCurvA1800B1890W47.P178.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P178.K,NarrowCurvA1800B1890W47.P178.mask,NarrowCurvA1800B1890W47.P178.coeff,e ▸ NarrowCurvA1800B1890W47.P178.cert⟩

private theorem r179 : ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox NarrowCurvA1800B1890W47.P179.p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 NarrowCurvA1800B1890W47.P179.p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) NarrowCurvA1800B1890W47.P179.p = some (stateBox NarrowCurvA1800B1890W47.P179.p) := by
  have e : NarrowCurvA1800B1890W47.P179.R = stateBox NarrowCurvA1800B1890W47.P179.p := by decide +kernel
  exact ⟨NarrowCurvA1800B1890W47.P179.K,NarrowCurvA1800B1890W47.P179.mask,NarrowCurvA1800B1890W47.P179.coeff,e ▸ NarrowCurvA1800B1890W47.P179.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : NarrowCurvTimeW47 := (⟨8,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some (stateBox p) := by
  fin_cases k <;> cases t
  · exact r160
  · exact r161
  · exact r162
  · exact r163
  · exact r164
  · exact r165
  · exact r166
  · exact r167
  · exact r168
  · exact r169
  · exact r170
  · exact r171
  · exact r172
  · exact r173
  · exact r174
  · exact r175
  · exact r176
  · exact r177
  · exact r178
  · exact r179
#print axioms checked
end MathProofs.SequentialRobustLearning.NarrowCurvAssemblyA1800B1890W47.Panel08
