import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small2
def coeff : Coeff := integerCoeff (6:ℤ) (-9:ℤ) (3:ℤ) (7:ℤ) (9:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,1],![0,0,2],![1,1,1],![2,2,2]]
def weights : Fin 4→ℝ := ![12,6,8,1]
theorem check : finiteCheck 2 (6:ℤ) (-9:ℤ) (3:ℤ) (7:ℤ) (9:ℤ) := by decide
theorem mass : RawMassCert 2 counts weights 27 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 2 = (20:ℝ)/27 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 2 (6:ℤ) (-9:ℤ) (3:ℤ) (7:ℤ) (9:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small2

namespace Small3
def coeff : Coeff := integerCoeff (54:ℤ) (-45:ℤ) (9:ℤ) (25:ℤ) (21:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,2],![0,0,3],![1,1,1],![3,3,3]]
def weights : Fin 4→ℝ := ![6,2,12,1]
theorem check : finiteCheck 3 (54:ℤ) (-45:ℤ) (9:ℤ) (25:ℤ) (21:ℤ) := by decide
theorem mass : RawMassCert 3 counts weights 21 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 3 = (139:ℝ)/189 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 3 (54:ℤ) (-45:ℤ) (9:ℤ) (25:ℤ) (21:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small3

namespace Small4
def coeff : Coeff := integerCoeff (156:ℤ) (-97:ℤ) (15:ℤ) (38:ℤ) (24:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![3,0,0],![4,4,4],![1,1,1],![2,1,1]]
def weights : Fin 4→ℝ := ![6,1,2,18]
theorem check : finiteCheck 4 (156:ℤ) (-97:ℤ) (15:ℤ) (38:ℤ) (24:ℤ) := by decide
theorem mass : RawMassCert 4 counts weights 27 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 4 = (209:ℝ)/288 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 4 (156:ℤ) (-97:ℤ) (15:ℤ) (38:ℤ) (24:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small4

namespace Small5
def coeff : Coeff := integerCoeff (680:ℤ) (-342:ℤ) (43:ℤ) (108:ℤ) (55:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,4],![1,1,2],![2,2,2],![5,5,5]]
def weights : Fin 4→ℝ := ![54,126,110,7]
theorem check : finiteCheck 5 (680:ℤ) (-342:ℤ) (43:ℤ) (108:ℤ) (55:ℤ) := by decide
theorem mass : RawMassCert 5 counts weights 297 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 5 = (991:ℝ)/1375 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 5 (680:ℤ) (-342:ℤ) (43:ℤ) (108:ℤ) (55:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small5

namespace Small6
def coeff : Coeff := integerCoeff (2160:ℤ) (-972:ℤ) (108:ℤ) (280:ℤ) (123:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,4],![0,0,5],![2,2,2],![6,6,6]]
def weights : Fin 4→ℝ := ![4,4,32,1]
theorem check : finiteCheck 6 (2160:ℤ) (-972:ℤ) (108:ℤ) (280:ℤ) (123:ℤ) := by decide
theorem mass : RawMassCert 6 counts weights 41 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 6 = (797:ℝ)/1107 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 6 (2160:ℤ) (-972:ℤ) (108:ℤ) (280:ℤ) (123:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small6

end
end MathProofs.CorrelationGapBlockGridReduction
