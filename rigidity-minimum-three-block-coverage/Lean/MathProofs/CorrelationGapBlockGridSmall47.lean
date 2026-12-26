import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small47
def coeff : Coeff := integerCoeff (17937281160:ℤ) (-898461589:ℤ) (11250739:ℤ) (30015000:ℤ) (1586568:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![40,0,0],![47,47,47],![16,15,15],![16,16,15]]
def weights : Fin 4→ℝ := ![67727,12207,673369,2816475]
theorem check : finiteCheck 47 (17937281160:ℤ) (-898461589:ℤ) (11250739:ℤ) (30015000:ℤ) (1586568:ℤ) := by decide
theorem mass : RawMassCert 47 counts weights 3569778 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 47 = (1855249177:ℝ)/2628546534 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 47 (17937281160:ℤ) (-898461589:ℤ) (11250739:ℤ) (30015000:ℤ) (1586568:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small47

namespace Small48
def coeff : Coeff := integerCoeff (7096320:ℤ) (-351488:ℤ) (4352:ℤ) (11592:ℤ) (603:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![40,0,0],![48,48,48],![15,16,16],![16,16,16]]
def weights : Fin 4→ℝ := ![12,2,96,493]
theorem check : finiteCheck 48 (7096320:ℤ) (-351488:ℤ) (4352:ℤ) (11592:ℤ) (603:ℤ) := by decide
theorem mass : RawMassCert 48 counts weights 603 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 48 = (11491:ℝ)/16281 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 48 (7096320:ℤ) (-351488:ℤ) (4352:ℤ) (11592:ℤ) (603:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small48

namespace Small49
def coeff : Coeff := integerCoeff (54001920:ℤ) (-2571968:ℤ) (30624:ℤ) (81841:ℤ) (4131:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![42,0,0],![49,49,49],![16,16,16],![17,16,16]]
def weights : Fin 4→ℝ := ![7392,1345,80066,320166]
theorem check : finiteCheck 49 (54001920:ℤ) (-2571968:ℤ) (30624:ℤ) (81841:ℤ) (4131:ℤ) := by decide
theorem mass : RawMassCert 49 counts weights 408969 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 49 = (20999431:ℝ)/29755593 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 49 (54001920:ℤ) (-2571968:ℤ) (30624:ℤ) (81841:ℤ) (4131:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small49

namespace Small50
def coeff : Coeff := integerCoeff (42392126200:ℤ) (-1994938208:ℤ) (23466856:ℤ) (62626408:ℤ) (3110807:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![43,0,0],![50,50,50],![17,16,16],![17,17,16]]
def weights : Fin 4→ℝ := ![163300,30121,1869000,7270000]
theorem check : finiteCheck 50 (42392126200:ℤ) (-1994938208:ℤ) (23466856:ℤ) (62626408:ℤ) (3110807:ℤ) := by decide
theorem mass : RawMassCert 50 counts weights 9332421 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 50 = (823217243:ℝ)/1166552625 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 50 (42392126200:ℤ) (-1994938208:ℤ) (23466856:ℤ) (62626408:ℤ) (3110807:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small50

namespace Small51
def coeff : Coeff := integerCoeff (157810473:ℤ) (-7348403:ℤ) (85544:ℤ) (227885:ℤ) (11151:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![43,0,0],![51,51,51],![16,17,17],![17,17,17]]
def weights : Fin 4→ℝ := ![204,35,1938,8974]
theorem check : finiteCheck 51 (157810473:ℤ) (-7348403:ℤ) (85544:ℤ) (227885:ℤ) (11151:ℤ) := by decide
theorem mass : RawMassCert 51 counts weights 11151 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 51 = (212461:ℝ)/301077 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 51 (157810473:ℤ) (-7348403:ℤ) (85544:ℤ) (227885:ℤ) (11151:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small51

end
end MathProofs.CorrelationGapBlockGridReduction
