import MathProofs.SequentialMiddleScalarA2165B2263W48Midpoint
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P160to163
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P164to167
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P168to171
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P172to175
import MathProofs.SequentialMiddleCurvatureA2165B2263W48BatchW49P176to179

open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvAssemblyA2165B2263W47.Panel08
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open MiddleScalarA2165B2263W48

private theorem r160 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P160.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P160.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P160.p = some (stateBox MiddleCurvA2165B2263W48.P160.p) := by
  have e : MiddleCurvA2165B2263W48.P160.R = stateBox MiddleCurvA2165B2263W48.P160.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P160.K,MiddleCurvA2165B2263W48.P160.mask,MiddleCurvA2165B2263W48.P160.coeff,e ▸ MiddleCurvA2165B2263W48.P160.cert⟩

private theorem r161 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P161.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P161.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P161.p = some (stateBox MiddleCurvA2165B2263W48.P161.p) := by
  have e : MiddleCurvA2165B2263W48.P161.R = stateBox MiddleCurvA2165B2263W48.P161.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P161.K,MiddleCurvA2165B2263W48.P161.mask,MiddleCurvA2165B2263W48.P161.coeff,e ▸ MiddleCurvA2165B2263W48.P161.cert⟩

private theorem r162 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P162.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P162.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P162.p = some (stateBox MiddleCurvA2165B2263W48.P162.p) := by
  have e : MiddleCurvA2165B2263W48.P162.R = stateBox MiddleCurvA2165B2263W48.P162.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P162.K,MiddleCurvA2165B2263W48.P162.mask,MiddleCurvA2165B2263W48.P162.coeff,e ▸ MiddleCurvA2165B2263W48.P162.cert⟩

private theorem r163 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P163.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P163.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P163.p = some (stateBox MiddleCurvA2165B2263W48.P163.p) := by
  have e : MiddleCurvA2165B2263W48.P163.R = stateBox MiddleCurvA2165B2263W48.P163.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P163.K,MiddleCurvA2165B2263W48.P163.mask,MiddleCurvA2165B2263W48.P163.coeff,e ▸ MiddleCurvA2165B2263W48.P163.cert⟩

private theorem r164 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P164.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P164.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P164.p = some (stateBox MiddleCurvA2165B2263W48.P164.p) := by
  have e : MiddleCurvA2165B2263W48.P164.R = stateBox MiddleCurvA2165B2263W48.P164.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P164.K,MiddleCurvA2165B2263W48.P164.mask,MiddleCurvA2165B2263W48.P164.coeff,e ▸ MiddleCurvA2165B2263W48.P164.cert⟩

private theorem r165 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P165.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P165.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P165.p = some (stateBox MiddleCurvA2165B2263W48.P165.p) := by
  have e : MiddleCurvA2165B2263W48.P165.R = stateBox MiddleCurvA2165B2263W48.P165.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P165.K,MiddleCurvA2165B2263W48.P165.mask,MiddleCurvA2165B2263W48.P165.coeff,e ▸ MiddleCurvA2165B2263W48.P165.cert⟩

private theorem r166 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P166.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P166.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P166.p = some (stateBox MiddleCurvA2165B2263W48.P166.p) := by
  have e : MiddleCurvA2165B2263W48.P166.R = stateBox MiddleCurvA2165B2263W48.P166.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P166.K,MiddleCurvA2165B2263W48.P166.mask,MiddleCurvA2165B2263W48.P166.coeff,e ▸ MiddleCurvA2165B2263W48.P166.cert⟩

private theorem r167 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P167.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P167.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P167.p = some (stateBox MiddleCurvA2165B2263W48.P167.p) := by
  have e : MiddleCurvA2165B2263W48.P167.R = stateBox MiddleCurvA2165B2263W48.P167.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P167.K,MiddleCurvA2165B2263W48.P167.mask,MiddleCurvA2165B2263W48.P167.coeff,e ▸ MiddleCurvA2165B2263W48.P167.cert⟩

private theorem r168 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P168.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P168.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P168.p = some (stateBox MiddleCurvA2165B2263W48.P168.p) := by
  have e : MiddleCurvA2165B2263W48.P168.R = stateBox MiddleCurvA2165B2263W48.P168.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P168.K,MiddleCurvA2165B2263W48.P168.mask,MiddleCurvA2165B2263W48.P168.coeff,e ▸ MiddleCurvA2165B2263W48.P168.cert⟩

private theorem r169 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P169.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P169.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P169.p = some (stateBox MiddleCurvA2165B2263W48.P169.p) := by
  have e : MiddleCurvA2165B2263W48.P169.R = stateBox MiddleCurvA2165B2263W48.P169.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P169.K,MiddleCurvA2165B2263W48.P169.mask,MiddleCurvA2165B2263W48.P169.coeff,e ▸ MiddleCurvA2165B2263W48.P169.cert⟩

private theorem r170 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P170.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P170.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P170.p = some (stateBox MiddleCurvA2165B2263W48.P170.p) := by
  have e : MiddleCurvA2165B2263W48.P170.R = stateBox MiddleCurvA2165B2263W48.P170.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P170.K,MiddleCurvA2165B2263W48.P170.mask,MiddleCurvA2165B2263W48.P170.coeff,e ▸ MiddleCurvA2165B2263W48.P170.cert⟩

private theorem r171 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P171.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P171.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P171.p = some (stateBox MiddleCurvA2165B2263W48.P171.p) := by
  have e : MiddleCurvA2165B2263W48.P171.R = stateBox MiddleCurvA2165B2263W48.P171.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P171.K,MiddleCurvA2165B2263W48.P171.mask,MiddleCurvA2165B2263W48.P171.coeff,e ▸ MiddleCurvA2165B2263W48.P171.cert⟩

private theorem r172 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P172.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P172.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P172.p = some (stateBox MiddleCurvA2165B2263W48.P172.p) := by
  have e : MiddleCurvA2165B2263W48.P172.R = stateBox MiddleCurvA2165B2263W48.P172.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P172.K,MiddleCurvA2165B2263W48.P172.mask,MiddleCurvA2165B2263W48.P172.coeff,e ▸ MiddleCurvA2165B2263W48.P172.cert⟩

private theorem r173 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P173.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P173.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P173.p = some (stateBox MiddleCurvA2165B2263W48.P173.p) := by
  have e : MiddleCurvA2165B2263W48.P173.R = stateBox MiddleCurvA2165B2263W48.P173.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P173.K,MiddleCurvA2165B2263W48.P173.mask,MiddleCurvA2165B2263W48.P173.coeff,e ▸ MiddleCurvA2165B2263W48.P173.cert⟩

private theorem r174 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P174.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P174.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P174.p = some (stateBox MiddleCurvA2165B2263W48.P174.p) := by
  have e : MiddleCurvA2165B2263W48.P174.R = stateBox MiddleCurvA2165B2263W48.P174.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P174.K,MiddleCurvA2165B2263W48.P174.mask,MiddleCurvA2165B2263W48.P174.coeff,e ▸ MiddleCurvA2165B2263W48.P174.cert⟩

private theorem r175 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P175.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P175.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P175.p = some (stateBox MiddleCurvA2165B2263W48.P175.p) := by
  have e : MiddleCurvA2165B2263W48.P175.R = stateBox MiddleCurvA2165B2263W48.P175.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P175.K,MiddleCurvA2165B2263W48.P175.mask,MiddleCurvA2165B2263W48.P175.coeff,e ▸ MiddleCurvA2165B2263W48.P175.cert⟩

private theorem r176 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P176.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P176.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P176.p = some (stateBox MiddleCurvA2165B2263W48.P176.p) := by
  have e : MiddleCurvA2165B2263W48.P176.R = stateBox MiddleCurvA2165B2263W48.P176.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P176.K,MiddleCurvA2165B2263W48.P176.mask,MiddleCurvA2165B2263W48.P176.coeff,e ▸ MiddleCurvA2165B2263W48.P176.cert⟩

private theorem r177 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P177.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P177.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P177.p = some (stateBox MiddleCurvA2165B2263W48.P177.p) := by
  have e : MiddleCurvA2165B2263W48.P177.R = stateBox MiddleCurvA2165B2263W48.P177.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P177.K,MiddleCurvA2165B2263W48.P177.mask,MiddleCurvA2165B2263W48.P177.coeff,e ▸ MiddleCurvA2165B2263W48.P177.cert⟩

private theorem r178 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P178.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P178.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P178.p = some (stateBox MiddleCurvA2165B2263W48.P178.p) := by
  have e : MiddleCurvA2165B2263W48.P178.R = stateBox MiddleCurvA2165B2263W48.P178.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P178.K,MiddleCurvA2165B2263W48.P178.mask,MiddleCurvA2165B2263W48.P178.coeff,e ▸ MiddleCurvA2165B2263W48.P178.cert⟩

private theorem r179 : ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox MiddleCurvA2165B2263W48.P179.p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 MiddleCurvA2165B2263W48.P179.p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) MiddleCurvA2165B2263W48.P179.p = some (stateBox MiddleCurvA2165B2263W48.P179.p) := by
  have e : MiddleCurvA2165B2263W48.P179.R = stateBox MiddleCurvA2165B2263W48.P179.p := by decide +kernel
  exact ⟨MiddleCurvA2165B2263W48.P179.K,MiddleCurvA2165B2263W48.P179.mask,MiddleCurvA2165B2263W48.P179.coeff,e ▸ MiddleCurvA2165B2263W48.P179.cert⟩

theorem checked (k : Fin 10) (t : Bool) :
    let p : MiddleCurvTimeW48 := (⟨8,by decide⟩,k,t)
    ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some (stateBox p) := by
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
end MathProofs.SequentialRobustLearning.MiddleCurvAssemblyA2165B2263W47.Panel08
