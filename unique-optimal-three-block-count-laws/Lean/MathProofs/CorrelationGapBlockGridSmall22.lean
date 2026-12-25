import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small22
def coeff : Coeff := integerCoeff (6287974:ℤ) (-668101:ℤ) (17745:ℤ) (47350:ℤ) (5326:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![19,0,0],![22,22,22],![7,7,7],![8,7,7]]
def weights : Fin 4→ℝ := ![13860,2621,73744,269280]
theorem check : finiteCheck 22 (6287974:ℤ) (-668101:ℤ) (17745:ℤ) (47350:ℤ) (5326:ℤ) := by decide
theorem mass : RawMassCert 22 counts weights 359505 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 22 = (228179:ℝ)/322223 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 22 (6287974:ℤ) (-668101:ℤ) (17745:ℤ) (47350:ℤ) (5326:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small22

namespace Small23
def coeff : Coeff := integerCoeff (84347555:ℤ) (-8709994:ℤ) (224771:ℤ) (598043:ℤ) (64861:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![19,0,0],![23,23,23],![8,7,7],![8,8,7]]
def weights : Fin 4→ℝ := ![7751,1337,30498,154997]
theorem check : finiteCheck 23 (84347555:ℤ) (-8709994:ℤ) (224771:ℤ) (598043:ℤ) (64861:ℤ) := by decide
theorem mass : RawMassCert 23 counts weights 194583 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 23 = (72869075:ℝ)/102934407 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 23 (84347555:ℤ) (-8709994:ℤ) (224771:ℤ) (598043:ℤ) (64861:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small23

namespace Small24
def coeff : Coeff := integerCoeff (426240:ℤ) (-43072:ℤ) (1088:ℤ) (2884:ℤ) (303:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![20,0,0],![24,24,24],![7,8,8],![8,8,8]]
def weights : Fin 4→ℝ := ![12,2,48,241]
theorem check : finiteCheck 24 (426240:ℤ) (-43072:ℤ) (1088:ℤ) (2884:ℤ) (303:ℤ) := by decide
theorem mass : RawMassCert 24 counts weights 303 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 24 = (5791:ℝ)/8181 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 24 (426240:ℤ) (-43072:ℤ) (1088:ℤ) (2884:ℤ) (303:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small24

namespace Small25
def coeff : Coeff := integerCoeff (3208800:ℤ) (-299884:ℤ) (7004:ℤ) (18705:ℤ) (1851:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![21,0,0],![25,25,25],![8,8,8],![9,8,8]]
def weights : Fin 4→ℝ := ![3400,601,16450,73950]
theorem check : finiteCheck 25 (3208800:ℤ) (-299884:ℤ) (7004:ℤ) (18705:ℤ) (1851:ℤ) := by decide
theorem mass : RawMassCert 25 counts weights 94401 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 25 = (818629:ℝ)/1156875 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 25 (3208800:ℤ) (-299884:ℤ) (7004:ℤ) (18705:ℤ) (1851:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small25

namespace Small26
def coeff : Coeff := integerCoeff (104612222:ℤ) (-9537483:ℤ) (217381:ℤ) (578558:ℤ) (55465:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![22,0,0],![26,26,26],![9,8,8],![9,9,8]]
def weights : Fin 4→ℝ := ![5629,1022,30628,129116]
theorem check : finiteCheck 26 (104612222:ℤ) (-9537483:ℤ) (217381:ℤ) (578558:ℤ) (55465:ℤ) := by decide
theorem mass : RawMassCert 26 counts weights 166395 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 26 = (19894012:ℝ)/28120755 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 26 (104612222:ℤ) (-9537483:ℤ) (217381:ℤ) (578558:ℤ) (55465:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small26

end
end MathProofs.CorrelationGapBlockGridReduction
