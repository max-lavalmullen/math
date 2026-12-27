import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small52
def coeff : Coeff := integerCoeff (1100275020:ℤ) (-49378081:ℤ) (553945:ℤ) (1480646:ℤ) (70422:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![45,0,0],![52,52,52],![17,17,17],![18,17,17]]
def weights : Fin 4→ℝ := ![61880,11499,762736,2861040]
theorem check : finiteCheck 52 (1100275020:ℤ) (-49378081:ℤ) (553945:ℤ) (1480646:ℤ) (70422:ℤ) := by decide
theorem mass : RawMassCert 52 counts weights 3697155 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 52 = (50386495:ℝ)/71407908 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 52 (1100275020:ℤ) (-49378081:ℤ) (553945:ℤ) (1480646:ℤ) (70422:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small52

namespace Small53
def coeff : Coeff := integerCoeff (31080928860:ℤ) (-1379211923:ℤ) (15300547:ℤ) (40830786:ℤ) (1913022:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![45,0,0],![53,53,53],![18,17,17],![18,18,17]]
def weights : Fin 4→ℝ := ![97361,17398,1065300,4559007]
theorem check : finiteCheck 53 (31080928860:ℤ) (-1379211923:ℤ) (15300547:ℤ) (40830786:ℤ) (1913022:ℤ) := by decide
theorem mass : RawMassCert 53 counts weights 5739066 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 53 = (5687290715:ℝ)/8060518197 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 53 (31080928860:ℤ) (-1379211923:ℤ) (15300547:ℤ) (40830786:ℤ) (1913022:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small53

namespace Small54
def coeff : Coeff := integerCoeff (11938104:ℤ) (-524484:ℤ) (5760:ℤ) (15350:ℤ) (709:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![46,0,0],![54,54,54],![17,18,18],![18,18,18]]
def weights : Fin 4→ℝ := ![108,19,1188,5066]
theorem check : finiteCheck 54 (11938104:ℤ) (-524484:ℤ) (5760:ℤ) (15350:ℤ) (709:ℤ) := by decide
theorem mass : RawMassCert 54 counts weights 6381 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 54 = (121559:ℝ)/172287 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 54 (11938104:ℤ) (-524484:ℤ) (5760:ℤ) (15350:ℤ) (709:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small54

namespace Small55
def coeff : Coeff := integerCoeff (1126910070:ℤ) (-47813283:ℤ) (507159:ℤ) (1355486:ℤ) (60954:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![47,0,0],![55,55,55],![18,18,18],![19,18,18]]
def weights : Fin 4→ℝ := ![54945,9907,650210,2667885]
theorem check : finiteCheck 55 (1126910070:ℤ) (-47813283:ℤ) (507159:ℤ) (1355486:ℤ) (60954:ℤ) := by decide
theorem mass : RawMassCert 55 counts weights 3382947 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 55 = (195129733:ℝ)/276578775 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 55 (1126910070:ℤ) (-47813283:ℤ) (507159:ℤ) (1355486:ℤ) (60954:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small55

namespace Small56
def coeff : Coeff := integerCoeff (23296439040:ℤ) (-977989328:ℤ) (10263476:ℤ) (27394134:ℤ) (1214451:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![48,0,0],![56,56,56],![19,18,18],![19,19,18]]
def weights : Fin 4→ℝ := ![8212,1499,102192,408576]
theorem check : finiteCheck 56 (23296439040:ℤ) (-977989328:ℤ) (10263476:ℤ) (27394134:ℤ) (1214451:ℤ) := by decide
theorem mass : RawMassCert 56 counts weights 520479 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 56 = (1007555665:ℝ)/1428194376 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 56 (23296439040:ℤ) (-977989328:ℤ) (10263476:ℤ) (27394134:ℤ) (1214451:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small56

end
end MathProofs.CorrelationGapBlockGridReduction
