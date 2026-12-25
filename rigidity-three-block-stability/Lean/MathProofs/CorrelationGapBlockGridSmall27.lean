import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small27
def coeff : Coeff := integerCoeff (657558:ℤ) (-58797:ℤ) (1314:ℤ) (3488:ℤ) (325:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![22,0,0],![27,27,27],![8,9,9],![9,9,9]]
def weights : Fin 4→ℝ := ![108,17,378,2422]
theorem check : finiteCheck 27 (657558:ℤ) (-58797:ℤ) (1314:ℤ) (3488:ℤ) (325:ℤ) := by decide
theorem mass : RawMassCert 27 counts weights 2925 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 27 = (55867:ℝ)/78975 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 27 (657558:ℤ) (-58797:ℤ) (1314:ℤ) (3488:ℤ) (325:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small27

namespace Small28
def coeff : Coeff := integerCoeff (6586272:ℤ) (-549396:ℤ) (11457:ℤ) (30592:ℤ) (2703:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![24,0,0],![28,28,28],![9,9,9],![10,9,9]]
def weights : Fin 4→ℝ := ![4788,883,30296,118104]
theorem check : finiteCheck 28 (6586272:ℤ) (-549396:ℤ) (11457:ℤ) (30592:ℤ) (2703:ℤ) := by decide
theorem mass : RawMassCert 28 counts weights 154071 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 28 = (2248037:ℝ)/3178728 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 28 (6586272:ℤ) (-549396:ℤ) (11457:ℤ) (30592:ℤ) (2703:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small28

namespace Small29
def coeff : Coeff := integerCoeff (155746675:ℤ) (-12710567:ℤ) (259228:ℤ) (690715:ℤ) (59315:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![25,0,0],![29,29,29],![10,9,9],![10,10,9]]
def weights : Fin 4→ℝ := ![15689,2961,108982,406203]
theorem check : finiteCheck 29 (155746675:ℤ) (-12710567:ℤ) (259228:ℤ) (690715:ℤ) (59315:ℤ) := by decide
theorem mass : RawMassCert 29 counts weights 533835 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 29 = (105814657:ℝ)/149651745 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 29 (155746675:ℤ) (-12710567:ℤ) (259228:ℤ) (690715:ℤ) (59315:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small29

namespace Small30
def coeff : Coeff := integerCoeff (1057500:ℤ) (-84800:ℤ) (1700:ℤ) (4515:ℤ) (378:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![25,0,0],![30,30,30],![9,10,10],![10,10,10]]
def weights : Fin 4→ℝ := ![6,1,30,152]
theorem check : finiteCheck 30 (1057500:ℤ) (-84800:ℤ) (1700:ℤ) (4515:ℤ) (378:ℤ) := by decide
theorem mass : RawMassCert 30 counts weights 189 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 30 = (3608:ℝ)/5103 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 30 (1057500:ℤ) (-84800:ℤ) (1700:ℤ) (4515:ℤ) (378:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small30

namespace Small31
def coeff : Coeff := integerCoeff (962550:ℤ) (-72505:ℤ) (1365:ℤ) (3647:ℤ) (291:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![27,0,0],![31,31,31],![10,10,10],![11,10,10]]
def weights : Fin 4→ℝ := ![6510,1241,50902,179676]
theorem check : finiteCheck 31 (962550:ℤ) (-72505:ℤ) (1365:ℤ) (3647:ℤ) (291:ℤ) := by decide
theorem mass : RawMassCert 31 counts weights 238329 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 31 = (593039:ℝ)/838953 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 31 (962550:ℤ) (-72505:ℤ) (1365:ℤ) (3647:ℤ) (291:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small31

end
end MathProofs.CorrelationGapBlockGridReduction
