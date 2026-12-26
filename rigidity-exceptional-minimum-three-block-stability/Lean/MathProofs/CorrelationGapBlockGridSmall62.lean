import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small62
def coeff : Coeff := integerCoeff (15761765612:ℤ) (-597223086:ℤ) (5657194:ℤ) (15101672:ℤ) (604501:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![53,0,0],![62,62,62],![21,20,20],![21,21,20]]
def weights : Fin 4→ℝ := ![78151,14145,1050621,4297592]
theorem check : finiteCheck 62 (15761765612:ℤ) (-597223086:ℤ) (5657194:ℤ) (15101672:ℤ) (604501:ℤ) := by decide
theorem mass : RawMassCert 62 counts weights 5440509 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 62 = (1229191147:ℝ)/1742776383 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 62 (15761765612:ℤ) (-597223086:ℤ) (5657194:ℤ) (15101672:ℤ) (604501:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small62

namespace Small63
def coeff : Coeff := integerCoeff (151667397:ℤ) (-5697573:ℤ) (53508:ℤ) (142653:ℤ) (5641:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![53,0,0],![63,63,63],![20,21,21],![21,21,21]]
def weights : Fin 4→ℝ := ![252,43,2898,13730]
theorem check : finiteCheck 63 (151667397:ℤ) (-5697573:ℤ) (53508:ℤ) (142653:ℤ) (5641:ℤ) := by decide
theorem mass : RawMassCert 63 counts weights 16923 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 63 = (322265:ℝ)/456921 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 63 (151667397:ℤ) (-5697573:ℤ) (53508:ℤ) (142653:ℤ) (5641:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small63

namespace Small64
def coeff : Coeff := integerCoeff (3770585280:ℤ) (-137474561:ℤ) (1253063:ℤ) (3349342:ℤ) (129432:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![55,0,0],![64,64,64],![21,21,21],![22,21,21]]
def weights : Fin 4→ℝ := ![28896,5267,414112,1638816]
theorem check : finiteCheck 64 (3770585280:ℤ) (-137474561:ℤ) (1253063:ℤ) (3349342:ℤ) (129432:ℤ) := by decide
theorem mass : RawMassCert 64 counts weights 2087091 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 64 = (280422373:ℝ)/397615104 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 64 (3770585280:ℤ) (-137474561:ℤ) (1253063:ℤ) (3349342:ℤ) (129432:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small64

namespace Small65
def coeff : Coeff := integerCoeff (17203847375:ℤ) (-621587190:ℤ) (5614363:ℤ) (14989073:ℤ) (572209:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![55,0,0],![65,65,65],![22,21,21],![22,22,21]]
def weights : Fin 4→ℝ := ![72098,12723,933010,4132050]
theorem check : finiteCheck 65 (17203847375:ℤ) (-621587190:ℤ) (5614363:ℤ) (14989073:ℤ) (572209:ℤ) := by decide
theorem mass : RawMassCert 65 counts weights 5149881 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 65 = (5114880271:ℝ)/7252749075 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 65 (17203847375:ℤ) (-621587190:ℤ) (5614363:ℤ) (14989073:ℤ) (572209:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small65

namespace Small66
def coeff : Coeff := integerCoeff (292479264:ℤ) (-10481020:ℤ) (93896:ℤ) (250360:ℤ) (9447:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![56,0,0],![66,66,66],![21,22,22],![22,22,22]]
def weights : Fin 4→ℝ := ![132,23,1716,7576]
theorem check : finiteCheck 66 (292479264:ℤ) (-10481020:ℤ) (93896:ℤ) (250360:ℤ) (9447:ℤ) := by decide
theorem mass : RawMassCert 66 counts weights 9447 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 66 = (179881:ℝ)/255069 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 66 (292479264:ℤ) (-10481020:ℤ) (93896:ℤ) (250360:ℤ) (9447:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small66

end
end MathProofs.CorrelationGapBlockGridReduction
