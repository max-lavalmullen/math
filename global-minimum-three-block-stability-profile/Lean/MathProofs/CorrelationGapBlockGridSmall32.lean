import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small32
def coeff : Coeff := integerCoeff (892754784:ℤ) (-65943081:ℤ) (1217707:ℤ) (3244404:ℤ) (252375:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![27,0,0],![32,32,32],![11,10,10],![11,11,10]]
def weights : Fin 4→ℝ := ![21152,3781,136224,595968]
theorem check : finiteCheck 32 (892754784:ℤ) (-65943081:ℤ) (1217707:ℤ) (3244404:ℤ) (252375:ℤ) := by decide
theorem mass : RawMassCert 32 counts weights 757125 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 32 = (136988371:ℝ)/193824000 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 32 (892754784:ℤ) (-65943081:ℤ) (1217707:ℤ) (3244404:ℤ) (252375:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small32

namespace Small33
def coeff : Coeff := integerCoeff (17776836:ℤ) (-1292159:ℤ) (23474:ℤ) (62414:ℤ) (4743:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![28,0,0],![33,33,33],![10,11,11],![11,11,11]]
def weights : Fin 4→ℝ := ![132,23,858,3730]
theorem check : finiteCheck 33 (17776836:ℤ) (-1292159:ℤ) (23474:ℤ) (62414:ℤ) (4743:ℤ) := by decide
theorem mass : RawMassCert 33 counts weights 4743 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 33 = (90505:ℝ)/128061 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 33 (17776836:ℤ) (-1292159:ℤ) (23474:ℤ) (62414:ℤ) (4743:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small33

namespace Small34
def coeff : Coeff := integerCoeff (250900518:ℤ) (-17228695:ℤ) (295757:ℤ) (790062:ℤ) (57480:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![29,0,0],![34,34,34],![11,11,11],![12,11,11]]
def weights : Fin 4→ℝ := ![4301,780,31535,128639]
theorem check : finiteCheck 34 (250900518:ℤ) (-17228695:ℤ) (295757:ℤ) (790062:ℤ) (57480:ℤ) := by decide
theorem mass : RawMassCert 34 counts weights 165255 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 34 = (11737943:ℝ)/16611720 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 34 (250900518:ℤ) (-17228695:ℤ) (295757:ℤ) (790062:ℤ) (57480:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small34

namespace Small35
def coeff : Coeff := integerCoeff (276368190:ℤ) (-18644123:ℤ) (314395:ℤ) (838122:ℤ) (59574:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![30,0,0],![35,35,35],![12,11,11],![12,12,11]]
def weights : Fin 4→ℝ := ![11102,2053,88200,345450]
theorem check : finiteCheck 35 (276368190:ℤ) (-18644123:ℤ) (314395:ℤ) (838122:ℤ) (59574:ℤ) := by decide
theorem mass : RawMassCert 35 counts weights 446805 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 35 = (11048537:ℝ)/15638175 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 35 (276368190:ℤ) (-18644123:ℤ) (314395:ℤ) (838122:ℤ) (59574:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small35

namespace Small36
def coeff : Coeff := integerCoeff (738720:ℤ) (-49104:ℤ) (816:ℤ) (2170:ℤ) (151:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![30,0,0],![36,36,36],![11,12,12],![12,12,12]]
def weights : Fin 4→ℝ := ![12,2,72,367]
theorem check : finiteCheck 36 (738720:ℤ) (-49104:ℤ) (816:ℤ) (2170:ℤ) (151:ℤ) := by decide
theorem mass : RawMassCert 36 counts weights 453 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 36 = (8641:ℝ)/12231 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 36 (738720:ℤ) (-49104:ℤ) (816:ℤ) (2170:ℤ) (151:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small36

end
end MathProofs.CorrelationGapBlockGridReduction
