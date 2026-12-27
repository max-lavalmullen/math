import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small12
def coeff : Coeff := integerCoeff (1440:ℤ) (-304:ℤ) (16:ℤ) (42:ℤ) (9:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![10,0,0],![12,12,12],![3,4,4],![4,4,4]]
def weights : Fin 4→ℝ := ![12,2,24,115]
theorem check : finiteCheck 12 (1440:ℤ) (-304:ℤ) (16:ℤ) (42:ℤ) (9:ℤ) := by decide
theorem mass : RawMassCert 12 counts weights 153 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 12 = (173:ℝ)/243 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 12 (1440:ℤ) (-304:ℤ) (16:ℤ) (42:ℤ) (9:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small12

namespace Small13
def coeff : Coeff := integerCoeff (128128:ℤ) (-23132:ℤ) (1044:ℤ) (2775:ℤ) (529:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![11,0,0],![13,13,13],![4,4,4],![5,4,4]]
def weights : Fin 4→ℝ := ![2808,521,7930,31590]
theorem check : finiteCheck 13 (128128:ℤ) (-23132:ℤ) (1044:ℤ) (2775:ℤ) (529:ℤ) := by decide
theorem mass : RawMassCert 13 counts weights 42849 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 13 = (190709:ℝ)/268203 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 13 (128128:ℤ) (-23132:ℤ) (1044:ℤ) (2775:ℤ) (529:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small13

namespace Small14
def coeff : Coeff := integerCoeff (5563152:ℤ) (-953724:ℤ) (40844:ℤ) (108132:ℤ) (19353:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![12,0,0],![14,14,14],![5,4,4],![5,5,4]]
def weights : Fin 4→ℝ := ![3388,659,11676,42336]
theorem check : finiteCheck 14 (5563152:ℤ) (-953724:ℤ) (40844:ℤ) (108132:ℤ) (19353:ℤ) := by decide
theorem mass : RawMassCert 14 counts weights 58059 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 14 = (2021165:ℝ)/2844891 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 14 (5563152:ℤ) (-953724:ℤ) (40844:ℤ) (108132:ℤ) (19353:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small14

namespace Small15
def coeff : Coeff := integerCoeff (94500:ℤ) (-15675:ℤ) (650:ℤ) (1710:ℤ) (291:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![12,0,0],![15,15,15],![4,5,5],![5,5,5]]
def weights : Fin 4→ℝ := ![20,3,30,238]
theorem check : finiteCheck 15 (94500:ℤ) (-15675:ℤ) (650:ℤ) (1710:ℤ) (291:ℤ) := by decide
theorem mass : RawMassCert 15 counts weights 291 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 15 = (5581:ℝ)/7857 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 15 (94500:ℤ) (-15675:ℤ) (650:ℤ) (1710:ℤ) (291:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small15

namespace Small16
def coeff : Coeff := integerCoeff (1428000:ℤ) (-209030:ℤ) (7645:ℤ) (20376:ℤ) (3153:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![14,0,0],![16,16,16],![5,5,5],![6,5,5]]
def weights : Fin 4→ℝ := ![1760,347,7584,24992]
theorem check : finiteCheck 16 (1428000:ℤ) (-209030:ℤ) (7645:ℤ) (20376:ℤ) (3153:ℤ) := by decide
theorem mass : RawMassCert 16 counts weights 34683 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 16 = (95479:ℝ)/134528 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 16 (1428000:ℤ) (-209030:ℤ) (7645:ℤ) (20376:ℤ) (3153:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small16

end
end MathProofs.CorrelationGapBlockGridReduction
