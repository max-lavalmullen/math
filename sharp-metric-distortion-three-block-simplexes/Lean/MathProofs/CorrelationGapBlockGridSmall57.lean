import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small57
def coeff : Coeff := integerCoeff (91855728:ℤ) (-3819741:ℤ) (39710:ℤ) (105830:ℤ) (4629:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![48,0,0],![57,57,57],![18,19,19],![19,19,19]]
def weights : Fin 4→ℝ := ![76,13,798,3742]
theorem check : finiteCheck 57 (91855728:ℤ) (-3819741:ℤ) (39710:ℤ) (105830:ℤ) (4629:ℤ) := by decide
theorem mass : RawMassCert 57 counts weights 4629 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 57 = (88171:ℝ)/124983 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 57 (91855728:ℤ) (-3819741:ℤ) (39710:ℤ) (105830:ℤ) (4629:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small57

namespace Small58
def coeff : Coeff := integerCoeff (525543800:ℤ) (-21144226:ℤ) (212667:ℤ) (568434:ℤ) (24239:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![50,0,0],![58,58,58],![19,19,19],![20,19,19]]
def weights : Fin 4→ℝ := ![128934,23707,1718540,6636708]
theorem check : finiteCheck 58 (525543800:ℤ) (-21144226:ℤ) (212667:ℤ) (568434:ℤ) (24239:ℤ) := by decide
theorem mass : RawMassCert 58 counts weights 8507889 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 58 = (86279903:ℝ)/122309994 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 58 (525543800:ℤ) (-21144226:ℤ) (212667:ℤ) (568434:ℤ) (24239:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small58

namespace Small59
def coeff : Coeff := integerCoeff (262625375450:ℤ) (-10460561059:ℤ) (104161071:ℤ) (278029310:ℤ) (11697010:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![50,0,0],![59,59,59],![20,19,19],![20,20,19]]
def weights : Fin 4→ℝ := ![269158,47767,3214084,14014506]
theorem check : finiteCheck 59 (262625375450:ℤ) (-10460561059:ℤ) (104161071:ℤ) (278029310:ℤ) (11697010:ℤ) := by decide
theorem mass : RawMassCert 59 counts weights 17545515 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 59 = (14360714619:ℝ)/20358645905 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 59 (262625375450:ℤ) (-10460561059:ℤ) (104161071:ℤ) (278029310:ℤ) (11697010:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small59

namespace Small60
def coeff : Coeff := integerCoeff (60588000:ℤ) (-2391600:ℤ) (23600:ℤ) (62910:ℤ) (2613:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![51,0,0],![60,60,60],![19,20,20],![20,20,20]]
def weights : Fin 4→ℝ := ![40,7,480,2086]
theorem check : finiteCheck 60 (60588000:ℤ) (-2391600:ℤ) (23600:ℤ) (62910:ℤ) (2613:ℤ) := by decide
theorem mass : RawMassCert 60 counts weights 2613 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 60 = (49765:ℝ)/70551 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 60 (60588000:ℤ) (-2391600:ℤ) (23600:ℤ) (62910:ℤ) (2613:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small60

namespace Small61
def coeff : Coeff := integerCoeff (1043429400:ℤ) (-39914870:ℤ) (381710:ℤ) (1020289:ℤ) (41367:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![52,0,0],![61,61,61],![20,20,20],![21,20,20]]
def weights : Fin 4→ℝ := ![75030,13429,963068,4036614]
theorem check : finiteCheck 61 (1043429400:ℤ) (-39914870:ℤ) (381710:ℤ) (1020289:ℤ) (41367:ℤ) := by decide
theorem mass : RawMassCert 61 counts weights 5088141 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 61 = (325710163:ℝ)/461779821 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 61 (1043429400:ℤ) (-39914870:ℤ) (381710:ℤ) (1020289:ℤ) (41367:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small61

end
end MathProofs.CorrelationGapBlockGridReduction
