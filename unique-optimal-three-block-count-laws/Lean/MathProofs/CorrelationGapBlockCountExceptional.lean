import MathProofs.CorrelationGapBlockZeroSmall12
import MathProofs.CorrelationGapBlockCountUniqueness
import MathProofs.CorrelationGapBlockCountWitness
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def exceptionTypes:Fin 5→Triple:=![(0,0,9),(0,0,10),(4,4,4),(3,4,4),(12,12,12)]
def exceptionWeights (t:ℝ):Fin 5→ℝ:=![16/9-136*t,108*t-4/3,29/9-189*t,216*t-8/3,t]
theorem exceptionTypes_inj:Function.Injective exceptionTypes:=by
  intro u v E
  fin_cases u <;> fin_cases v <;> norm_num [exceptionTypes] at E ⊢
theorem exception_roots (x:Triple)(H:x ∈ roots):∃v,x=exceptionTypes v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩ | exact ⟨4,by decide⟩
theorem nonneg_grid : GridNonneg 12 coeff.a coeff.b coeff.c coeff.d coeff.e:=
  finiteCheck_grid 12 1440 (-304) 16 42 9 (by norm_num) check
theorem exact_at_12:threeOpt 12=exactGridValue 12 coeff:=
  exact_from_grid_mass (by norm_num [coeff,integerCoeff]) nonneg_grid mass zero

structure ExceptionalCountLaw (q:Law (Ground 3 12))(t:ℝ):Prop where
  lower: (1:ℝ)/81 ≤ t
  upper: t ≤ (2:ℝ)/153
  support:∀S:Bundle (Ground 3 12),0 < q S→∃v,sortedBlockCounts S=exceptionTypes v
  mass_eq:∀v,countTypeMass q (exceptionTypes v)=exceptionWeights t v
  other_zero:∀x:Triple,(∀v,x≠exceptionTypes v)→countTypeMass q x=0

theorem exceptional_law (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 12):
    ExceptionalCountLaw q (countTypeMass q (12,12,12)):=by
  have E':expect q coverage=exactGridValue 12 coeff:=E.trans exact_at_12
  have H:∀S:Bundle (Ground 3 12),0 < q S→∃v,sortedBlockCounts S=exceptionTypes v:=by
    intro S hS
    have Z:=sortedCounts_zero (by decide) coeff q hq (by norm_num [coeff,integerCoeff]) nonneg_grid E' S hS
    have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
    change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
    have R:=zero_classified _ _ _ B.1 B.2 Z
    exact exception_roots _ R
  have M:=countTypeMass_moments (by decide) q hq exceptionTypes exceptionTypes_inj H
  rcases M with ⟨A,B,C,D⟩
  norm_num [exceptionTypes,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at A B C D
  have N0:=countTypeMass_nonneg hq (0,0,9)
  have N1:=countTypeMass_nonneg hq (0,0,10)
  have F0:countTypeMass q (0,0,9)=16/9-136*countTypeMass q (12,12,12):=by linarith only [A,B,C,D]
  have F1:countTypeMass q (0,0,10)=108*countTypeMass q (12,12,12)-4/3:=by linarith only [A,B,C,D]
  have F2:countTypeMass q (4,4,4)=29/9-189*countTypeMass q (12,12,12):=by linarith only [A,B,C,D]
  have F3:countTypeMass q (3,4,4)=216*countTypeMass q (12,12,12)-8/3:=by linarith only [A,B,C,D]
  refine ⟨by linarith only [N1,F1],by linarith only [N0,F0],H,?_,?_⟩
  · intro v
    fin_cases v <;> norm_num [exceptionTypes,exceptionWeights,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> linarith only [F0,F1,F2,F3]
  · intro x hx
    exact other_count_type_mass_zero q hq exceptionTypes H x hx

def loCounts:Fin 4→Fin 3→ℕ:=![![9,0,0],![12,12,12],![3,4,4],![4,4,4]]
def loWeights:Fin 4→ℝ:=![8,1,0,72]
theorem loMass:RawMassCert 12 loCounts loWeights 81:=by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [loCounts]
  · intro v;fin_cases v <;> norm_num [loWeights]
  · norm_num
  all_goals norm_num [loWeights,loCounts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem loZero:∀v,coeff.R (loCounts v 0) (loCounts v 1) (loCounts v 2)=0:=by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,loCounts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
def lawLo:Law (Ground 3 12):=countOrbitLaw loCounts (fun v=>loWeights v/81)
def lawHi:Law (Ground 3 12):=countOrbitLaw counts (fun v=>weights v/153)
theorem lawLo_PI:IsPI lawLo (fun _=>1/3):=normalized_mass_PI loMass
theorem lawHi_PI:IsPI lawHi (fun _=>1/3):=normalized_mass_PI mass
theorem lawLo_opt:expect lawLo coverage=threeOpt 12:=
  (countOrbit_attains (by norm_num [coeff,integerCoeff]) loMass loZero).trans exact_at_12.symm
theorem lawHi_opt:expect lawHi coverage=threeOpt 12:=
  (countOrbit_attains (by norm_num [coeff,integerCoeff]) mass zero).trans exact_at_12.symm
theorem lawLo_full:countTypeMass lawLo (12,12,12)=1/81:=by
  unfold lawLo
  rw [countOrbit_typeMass (by decide) loCounts loMass.count_le]
  norm_num [loCounts,loWeights,sortTriple,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem lawHi_full:countTypeMass lawHi (12,12,12)=2/153:=by
  unfold lawHi
  rw [countOrbit_typeMass (by decide) counts mass.count_le]
  norm_num [counts,weights,sortTriple,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem every_exception_mass_attained (t:ℝ)(hlo:1/81 ≤ t)(hhi:t ≤ 2/153):
    ∃q:Law (Ground 3 12),IsPI q (fun _=>1/3)∧expect q coverage=threeOpt 12∧ExceptionalCountLaw q t:=by
  let u:ℝ:=(t-1/81)/(2/153-1/81)
  have U:0≤u:=by unfold u;apply div_nonneg (by linarith);norm_num
  have V:u≤1:=by unfold u;apply (div_le_iff₀ (by norm_num:0<(2:ℝ)/153-1/81)).2;linarith
  let q:=mixLaw u lawLo lawHi
  have H:IsPI q (fun _=>1/3):=mix_PI u lawLo lawHi lawLo_PI lawHi_PI U V
  have E:expect q coverage=threeOpt 12:=by unfold q;rw [mix_expect,lawLo_opt,lawHi_opt];ring
  have T:countTypeMass q (12,12,12)=t:=by unfold q u;rw [mix_typeMass,lawLo_full,lawHi_full];ring
  have F:=exceptional_law q H E
  rw [T] at F
  exact ⟨q,H,E,F⟩
#print axioms exceptional_law
#print axioms every_exception_mass_attained
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
