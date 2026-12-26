import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small37
def coeff : Coeff := integerCoeff (107028864:ℤ) (-6752652:ℤ) (106500:ℤ) (284561:ℤ) (19023:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![32,0,0],![37,37,37],![12,12,12],![13,12,12]]
def weights : Fin 4→ℝ := ![33300,6221,293854,1093350]
theorem check : finiteCheck 37 (107028864:ℤ) (-6752652:ℤ) (106500:ℤ) (284561:ℤ) (19023:ℤ) := by decide
theorem mass : RawMassCert 37 counts weights 1426725 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 37 = (55187291:ℝ)/78127461 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 37 (107028864:ℤ) (-6752652:ℤ) (106500:ℤ) (284561:ℤ) (19023:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small37

namespace Small38
def coeff : Coeff := integerCoeff (5935473536:ℤ) (-368468124:ℤ) (5718268:ℤ) (15246548:ℤ) (997771:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![32,0,0],![38,38,38],![13,12,12],![13,13,12]]
def weights : Fin 4→ℝ := ![71212,12593,529796,2379712]
theorem check : finiteCheck 38 (5935473536:ℤ) (-368468124:ℤ) (5718268:ℤ) (15246548:ℤ) (997771:ℤ) := by decide
theorem mass : RawMassCert 38 counts weights 2993313 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 38 = (763211959:ℝ)/1080585993 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 38 (5935473536:ℤ) (-368468124:ℤ) (5718268:ℤ) (15246548:ℤ) (997771:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small38

namespace Small39
def coeff : Coeff := integerCoeff (13702689:ℤ) (-839085:ℤ) (12844:ℤ) (34177:ℤ) (2193:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![33,0,0],![39,39,39],![12,13,13],![13,13,13]]
def weights : Fin 4→ℝ := ![52,9,390,1742]
theorem check : finiteCheck 39 (13702689:ℤ) (-839085:ℤ) (12844:ℤ) (34177:ℤ) (2193:ℤ) := by decide
theorem mass : RawMassCert 39 counts weights 2193 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 39 = (41819:ℝ)/59211 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 39 (13702689:ℤ) (-839085:ℤ) (12844:ℤ) (34177:ℤ) (2193:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small39

namespace Small40
def coeff : Coeff := integerCoeff (110093360:ℤ) (-6424418:ℤ) (93717:ℤ) (250424:ℤ) (15485:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![34,0,0],![40,40,40],![13,13,13],![14,13,13]]
def weights : Fin 4→ℝ := ![16848,3019,140432,592272]
theorem check : finiteCheck 40 (110093360:ℤ) (-6424418:ℤ) (93717:ℤ) (250424:ℤ) (15485:ℤ) := by decide
theorem mass : RawMassCert 40 counts weights 752571 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 40 = (8748137:ℝ)/12388000 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 40 (110093360:ℤ) (-6424418:ℤ) (93717:ℤ) (250424:ℤ) (15485:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small40

namespace Small41
def coeff : Coeff := integerCoeff (10391548195:ℤ) (-597429542:ℤ) (8586519:ℤ) (22899541:ℤ) (1388429:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![35,0,0],![41,41,41],![14,13,13],![14,14,13]]
def weights : Fin 4→ℝ := ![89626,16333,801550,3257778]
theorem check : finiteCheck 41 (10391548195:ℤ) (-597429542:ℤ) (8586519:ℤ) (22899541:ℤ) (1388429:ℤ) := by decide
theorem mass : RawMassCert 41 counts weights 4165287 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 41 = (1648022785:ℝ)/2333949149 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 41 (10391548195:ℤ) (-597429542:ℤ) (8586519:ℤ) (22899541:ℤ) (1388429:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small41

end
end MathProofs.CorrelationGapBlockGridReduction
