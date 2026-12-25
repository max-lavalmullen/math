import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small67
def coeff : Coeff := integerCoeff (2432489136:ℤ) (-84715598:ℤ) (737550:ℤ) (1971589:ℤ) (72777:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![57,0,0],![67,67,67],![22,22,22],![23,22,22]]
def weights : Fin 4→ℝ := ![132660,23599,1835666,7832970]
theorem check : finiteCheck 67 (2432489136:ℤ) (-84715598:ℤ) (737550:ℤ) (1971589:ℤ) (72777:ℤ) := by decide
theorem mass : RawMassCert 67 counts weights 9824895 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 67 = (691149949:ℝ)/980087859 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 67 (2432489136:ℤ) (-84715598:ℤ) (737550:ℤ) (1971589:ℤ) (72777:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small67

namespace Small68
def coeff : Coeff := integerCoeff (359721228352:ℤ) (-12420097304:ℤ) (107207020:ℤ) (286223698:ℤ) (10443251:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![58,0,0],![68,68,68],![23,22,22],![23,23,22]]
def weights : Fin 4→ℝ := ![413032,74233,5965368,24877120]
theorem check : finiteCheck 68 (359721228352:ℤ) (-12420097304:ℤ) (107207020:ℤ) (286223698:ℤ) (10443251:ℤ) := by decide
theorem mass : RawMassCert 68 counts weights 31329753 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 68 = (12769581299:ℝ)/18108597234 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 68 (359721228352:ℤ) (-12420097304:ℤ) (107207020:ℤ) (286223698:ℤ) (10443251:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small68

namespace Small69
def coeff : Coeff := integerCoeff (717682662:ℤ) (-24585275:ℤ) (210542:ℤ) (561476:ℤ) (20259:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![58,0,0],![69,69,69],![22,23,23],![23,23,23]]
def weights : Fin 4→ℝ := ![276,47,3450,16486]
theorem check : finiteCheck 69 (717682662:ℤ) (-24585275:ℤ) (210542:ℤ) (561476:ℤ) (20259:ℤ) := by decide
theorem mass : RawMassCert 69 counts weights 20259 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 69 = (385717:ℝ)/546993 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 69 (717682662:ℤ) (-24585275:ℤ) (210542:ℤ) (561476:ℤ) (20259:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small69

namespace Small70
def coeff : Coeff := integerCoeff (128420040:ℤ) (-4280714:ℤ) (35673:ℤ) (95354:ℤ) (3369:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![60,0,0],![70,70,70],![23,23,23],![24,23,23]]
def weights : Fin 4→ℝ := ![30268,5477,464100,1875300]
theorem check : finiteCheck 70 (128420040:ℤ) (-4280714:ℤ) (35673:ℤ) (95354:ℤ) (3369:ℤ) := by decide
theorem mass : RawMassCert 70 counts weights 2375145 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 70 = (3492101:ℝ)/4952430 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 70 (128420040:ℤ) (-4280714:ℤ) (35673:ℤ) (95354:ℤ) (3369:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small70

namespace Small71
def coeff : Coeff := integerCoeff (493907772713:ℤ) (-16328394852:ℤ) (134943379:ℤ) (360331697:ℤ) (12589735:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![61,0,0],![71,71,71],![24,23,23],![24,24,23]]
def weights : Fin 4→ℝ := ![470446,85955,7501150,29711654]
theorem check : finiteCheck 71 (493907772713:ℤ) (-16328394852:ℤ) (134943379:ℤ) (360331697:ℤ) (12589735:ℤ) := by decide
theorem mass : RawMassCert 71 counts weights 37769205 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v:Fin 4,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem optimum : threeOpt 71 = (134248283377:ℝ)/190394562405 := by
  have H:=exact_from_grid_mass (z:=coeff) (by norm_num [coeff,integerCoeff])
    (finiteCheck_grid 71 (493907772713:ℤ) (-16328394852:ℤ) (134943379:ℤ) (360331697:ℤ) (12589735:ℤ) (by norm_num) check) mass zero
  rw [H]
  norm_num [exactGridValue,coeff,integerCoeff]
#print axioms optimum
end Small71

end
end MathProofs.CorrelationGapBlockGridReduction
