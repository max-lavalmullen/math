import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small7
def coeff : Coeff := integerCoeff (1554:ℤ) (-529:ℤ) (45:ℤ) (118:ℤ) (42:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![6,0,0],![7,7,7],![2,2,2],![3,2,2]]
def weights : Fin 4→ℝ := ![5,1,9,30]
theorem check : finiteCheck 7 (1554:ℤ) (-529:ℤ) (45:ℤ) (118:ℤ) (42:ℤ) := by decide
theorem mass : RawMassCert 7 counts weights 45 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 7 = (2213:ℝ)/3087 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 7 (1554:ℤ) (-529:ℤ) (45:ℤ) (118:ℤ) (42:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small7

namespace Small8
def coeff : Coeff := integerCoeff (56728:ℤ) (-17337:ℤ) (1319:ℤ) (3454:ℤ) (1088:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![7,0,0],![8,8,8],![3,2,2],![3,3,2]]
def weights : Fin 4→ℝ := ![37,8,91,272]
theorem check : finiteCheck 8 (56728:ℤ) (-17337:ℤ) (1319:ℤ) (3454:ℤ) (1088:ℤ) := by decide
theorem mass : RawMassCert 8 counts weights 408 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 8 = (37337:ℝ)/52224 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 8 (56728:ℤ) (-17337:ℤ) (1319:ℤ) (3454:ℤ) (1088:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small8

namespace Small9
def coeff : Coeff := integerCoeff (567:ℤ) (-165:ℤ) (12:ℤ) (31:ℤ) (9:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![7,0,0],![9,9,9],![2,3,3],![3,3,3]]
def weights : Fin 4→ℝ := ![36,5,18,238]
theorem check : finiteCheck 9 (567:ℤ) (-165:ℤ) (12:ℤ) (31:ℤ) (9:ℤ) := by decide
theorem mass : RawMassCert 9 counts weights 297 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 9 = (521:ℝ)/729 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 9 (567:ℤ) (-165:ℤ) (12:ℤ) (31:ℤ) (9:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small9

namespace Small10
def coeff : Coeff := integerCoeff (6570:ℤ) (-1549:ℤ) (91:ℤ) (242:ℤ) (60:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![9,0,0],![10,10,10],![3,3,3],![4,3,3]]
def weights : Fin 4→ℝ := ![14,3,46,126]
theorem check : finiteCheck 10 (6570:ℤ) (-1549:ℤ) (91:ℤ) (242:ℤ) (60:ℤ) := by decide
theorem mass : RawMassCert 10 counts weights 189 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 10 = (3209:ℝ)/4500 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 10 (6570:ℤ) (-1549:ℤ) (91:ℤ) (242:ℤ) (60:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small10

namespace Small11
def coeff : Coeff := integerCoeff (929709:ℤ) (-204272:ℤ) (11219:ℤ) (29529:ℤ) (6747:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![9,0,0],![11,11,11],![4,3,3],![4,4,3]]
def weights : Fin 4→ℝ := ![1606,287,3102,15246]
theorem check : finiteCheck 11 (929709:ℤ) (-204272:ℤ) (11219:ℤ) (29529:ℤ) (6747:ℤ) := by decide
theorem mass : RawMassCert 11 counts weights 20241 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 11 = (1744181:ℝ)/2449161 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 11 (929709:ℤ) (-204272:ℤ) (11219:ℤ) (29529:ℤ) (6747:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small11

end
end MathProofs.CorrelationGapBlockGridReduction
