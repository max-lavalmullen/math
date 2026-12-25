import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small42
def coeff : Coeff := integerCoeff (4136580:ℤ) (-234808:ℤ) (3332:ℤ) (8869:ℤ) (528:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![35,0,0],![42,42,42],![13,14,14],![14,14,14]]
def weights : Fin 4→ℝ := ![6,1,42,215]
theorem check : finiteCheck 42 (4136580:ℤ) (-234808:ℤ) (3332:ℤ) (8869:ℤ) (528:ℤ) := by decide
theorem mass : RawMassCert 42 counts weights 264 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 42 = (5033:ℝ)/7128 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 42 (4136580:ℤ) (-234808:ℤ) (3332:ℤ) (8869:ℤ) (528:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small42

namespace Small43
def coeff : Coeff := integerCoeff (522013464:ℤ) (-28334306:ℤ) (384482:ℤ) (1027405:ℤ) (59097:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![37,0,0],![43,43,43],![14,14,14],![15,14,14]]
def weights : Fin 4→ℝ := ![104748,19279,1029506,3987906]
theorem check : finiteCheck 43 (522013464:ℤ) (-28334306:ℤ) (384482:ℤ) (1027405:ℤ) (59097:ℤ) := by decide
theorem mass : RawMassCert 43 counts weights 5141439 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 43 = (231437437:ℝ)/327811059 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 43 (522013464:ℤ) (-28334306:ℤ) (384482:ℤ) (1027405:ℤ) (59097:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small43

namespace Small44
def coeff : Coeff := integerCoeff (16542847112:ℤ) (-885635154:ℤ) (11852194:ℤ) (31617902:ℤ) (1785703:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![37,0,0],![44,44,44],![15,14,14],![15,15,14]]
def weights : Fin 4→ℝ := ![110968,19469,936496,4290176]
theorem check : finiteCheck 44 (16542847112:ℤ) (-885635154:ℤ) (11852194:ℤ) (31617902:ℤ) (1785703:ℤ) := by decide
theorem mass : RawMassCert 44 counts weights 5357109 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 44 = (457602910:ℝ)/648210189 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 44 (16542847112:ℤ) (-885635154:ℤ) (11852194:ℤ) (31617902:ℤ) (1785703:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small44

namespace Small45
def coeff : Coeff := integerCoeff (5617350:ℤ) (-297165:ℤ) (3930:ℤ) (10464:ℤ) (581:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![38,0,0],![45,45,45],![14,15,15],![15,15,15]]
def weights : Fin 4→ℝ := ![180,31,1530,6974]
theorem check : finiteCheck 45 (5617350:ℤ) (-297165:ℤ) (3930:ℤ) (10464:ℤ) (581:ℤ) := by decide
theorem mass : RawMassCert 45 counts weights 8715 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 45 = (166109:ℝ)/235305 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 45 (5617350:ℤ) (-297165:ℤ) (3930:ℤ) (10464:ℤ) (581:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small45

namespace Small46
def coeff : Coeff := integerCoeff (506580750:ℤ) (-25701885:ℤ) (325965:ℤ) (871214:ℤ) (46842:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![39,0,0],![46,46,46],![15,15,15],![16,15,15]]
def weights : Fin 4→ℝ := ![42780,7597,399464,1728312]
theorem check : finiteCheck 46 (506580750:ℤ) (-25701885:ℤ) (325965:ℤ) (871214:ℤ) (46842:ℤ) := by decide
theorem mass : RawMassCert 46 counts weights 2178153 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 46 = (26236216:ℝ)/37169127 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 46 (506580750:ℤ) (-25701885:ℤ) (325965:ℤ) (871214:ℤ) (46842:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small46

end
end MathProofs.CorrelationGapBlockGridReduction
