import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small17
def coeff : Coeff := integerCoeff (13384882:ℤ) (-1880945:ℤ) (66063:ℤ) (175252:ℤ) (25784:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![14,0,0],![17,17,17],![6,5,5],![6,6,5]]
def weights : Fin 4→ℝ := ![3077,537,9027,45373]
theorem check : finiteCheck 17 (13384882:ℤ) (-1880945:ℤ) (66063:ℤ) (175252:ℤ) (25784:ℤ) := by decide
theorem mass : RawMassCert 17 counts weights 58014 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 17 = (1321403:ℝ)/1862894 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 17 (13384882:ℤ) (-1880945:ℤ) (66063:ℤ) (175252:ℤ) (25784:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small17

namespace Small18
def coeff : Coeff := integerCoeff (43740:ℤ) (-5976:ℤ) (204:ℤ) (539:ℤ) (76:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![15,0,0],![18,18,18],![5,6,6],![6,6,6]]
def weights : Fin 4→ℝ := ![6,1,18,89]
theorem check : finiteCheck 18 (43740:ℤ) (-5976:ℤ) (204:ℤ) (539:ℤ) (76:ℤ) := by decide
theorem mass : RawMassCert 18 counts weights 114 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 18 = (2183:ℝ)/3078 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 18 (43740:ℤ) (-5976:ℤ) (204:ℤ) (539:ℤ) (76:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small18

namespace Small19
def coeff : Coeff := integerCoeff (1242144:ℤ) (-152930:ℤ) (4706:ℤ) (12551:ℤ) (1635:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![16,0,0],![19,19,19],![6,6,6],![7,6,6]]
def weights : Fin 4→ℝ := ![228,41,874,3762]
theorem check : finiteCheck 19 (1242144:ℤ) (-152930:ℤ) (4706:ℤ) (12551:ℤ) (1635:ℤ) := by decide
theorem mass : RawMassCert 19 counts weights 4905 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 19 = (1255103:ℝ)/1770705 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 19 (1242144:ℤ) (-152930:ℤ) (4706:ℤ) (12551:ℤ) (1635:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small19

namespace Small20
def coeff : Coeff := integerCoeff (66973880:ℤ) (-7973298:ℤ) (237274:ℤ) (630386:ℤ) (78721:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![17,0,0],![20,20,20],![7,6,6],![7,7,6]]
def weights : Fin 4→ℝ := ![10120,1883,44960,179200]
theorem check : finiteCheck 20 (66973880:ℤ) (-7973298:ℤ) (237274:ℤ) (630386:ℤ) (78721:ℤ) := by decide
theorem mass : RawMassCert 20 counts weights 236163 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 20 = (4183171:ℝ)/5904075 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 20 (66973880:ℤ) (-7973298:ℤ) (237274:ℤ) (630386:ℤ) (78721:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small20

namespace Small21
def coeff : Coeff := integerCoeff (1626849:ℤ) (-188993:ℤ) (5488:ℤ) (14525:ℤ) (1749:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![17,0,0],![21,21,21],![6,7,7],![7,7,7]]
def weights : Fin 4→ℝ := ![84,13,210,1442]
theorem check : finiteCheck 21 (1626849:ℤ) (-188993:ℤ) (5488:ℤ) (14525:ℤ) (1749:ℤ) := by decide
theorem mass : RawMassCert 21 counts weights 1749 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 21 = (33455:ℝ)/47223 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 21 (1626849:ℤ) (-188993:ℤ) (5488:ℤ) (14525:ℤ) (1749:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small21

end
end MathProofs.CorrelationGapBlockGridReduction
