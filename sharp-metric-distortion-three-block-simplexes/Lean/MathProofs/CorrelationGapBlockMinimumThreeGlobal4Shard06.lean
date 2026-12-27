import MathProofs.CorrelationGapBlockMinimumThreeGlobal4Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S4
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i096:mixedIntCert 3 roots 65 ![(39),(-39),(-65),(-39),(-65)] (160) ![(39),(-20),(66),(-122)]:=by decide +kernel
theorem c096:rationalCert 3 roots (maskData 96) (newK 96) (newDual 96):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(-1)] (32/13) ![(3/5),(-4/13),(66/65),(-122/65)]
  have H:=mixedIntCert_to_rat roots 65 ![(39),(-39),(-65),(-39),(-65)] (160) ![(39),(-20),(66),(-122)] (by decide) i096
  have S:(fun j:Fin 5=>((![(39),(-39),(-65),(-39),(-65)]:Fin 5→ℤ) j:ℚ)/((65:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(39),(-20),(66),(-122)]:Fin 4→ℤ) j:ℚ)/((65:ℤ):ℚ))=(![(3/5),(-4/13),(66/65),(-122/65)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((160:ℤ):ℚ)/((65:ℤ):ℚ)=(32/13:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i097:mixedIntCert 3 roots 195 ![(117),(-117),(-195),(-117),(-117)] (290) ![(117),(-20),(118),(-226)]:=by decide +kernel
theorem c097:rationalCert 3 roots (maskData 97) (newK 97) (newDual 97):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(-3/5)] (58/39) ![(3/5),(-4/39),(118/195),(-226/195)]
  have H:=mixedIntCert_to_rat roots 195 ![(117),(-117),(-195),(-117),(-117)] (290) ![(117),(-20),(118),(-226)] (by decide) i097
  have S:(fun j:Fin 5=>((![(117),(-117),(-195),(-117),(-117)]:Fin 5→ℤ) j:ℚ)/((195:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(-3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(117),(-20),(118),(-226)]:Fin 4→ℤ) j:ℚ)/((195:ℤ):ℚ))=(![(3/5),(-4/39),(118/195),(-226/195)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((290:ℤ):ℚ)/((195:ℤ):ℚ)=(58/39:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i098:mixedIntCert 3 roots 5 ![(3),(-3),(-5),(-3),(3)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c098:rationalCert 3 roots (maskData 98) (newK 98) (newDual 98):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(3/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(3),(-3),(-5),(-3),(3)] (0) ![(5),(0),(0),(0)] (by decide) i098
  have S:(fun j:Fin 5=>((![(3),(-3),(-5),(-3),(3)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i099:mixedIntCert 3 roots 5 ![(3),(-3),(-5),(-3),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c099:rationalCert 3 roots (maskData 99) (newK 99) (newDual 99):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(3),(-3),(-5),(-3),(5)] (0) ![(5),(0),(0),(0)] (by decide) i099
  have S:(fun j:Fin 5=>((![(3),(-3),(-5),(-3),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i100:mixedIntCert 3 roots 5 ![(3),(5),(3),(-3),(-5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c100:rationalCert 3 roots (maskData 100) (newK 100) (newDual 100):=by
  change rationalCert 3 roots ![(3/5),(1),(3/5),(-3/5),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(3),(5),(3),(-3),(-5)] (0) ![(5),(0),(0),(0)] (by decide) i100
  have S:(fun j:Fin 5=>((![(3),(5),(3),(-3),(-5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(1),(3/5),(-3/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i101:mixedIntCert 3 roots 5 ![(3),(5),(3),(-3),(-3)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c101:rationalCert 3 roots (maskData 101) (newK 101) (newDual 101):=by
  change rationalCert 3 roots ![(3/5),(1),(3/5),(-3/5),(-3/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(3),(5),(3),(-3),(-3)] (0) ![(5),(0),(0),(0)] (by decide) i101
  have S:(fun j:Fin 5=>((![(3),(5),(3),(-3),(-3)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(1),(3/5),(-3/5),(-3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i102:mixedIntCert 3 roots 5 ![(3),(5),(3),(-3),(3)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c102:rationalCert 3 roots (maskData 102) (newK 102) (newDual 102):=by
  change rationalCert 3 roots ![(3/5),(1),(3/5),(-3/5),(3/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(3),(5),(3),(-3),(3)] (0) ![(5),(0),(0),(0)] (by decide) i102
  have S:(fun j:Fin 5=>((![(3),(5),(3),(-3),(3)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(1),(3/5),(-3/5),(3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i103:mixedIntCert 3 roots 5 ![(3),(5),(3),(-3),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c103:rationalCert 3 roots (maskData 103) (newK 103) (newDual 103):=by
  change rationalCert 3 roots ![(3/5),(1),(3/5),(-3/5),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(3),(5),(3),(-3),(5)] (0) ![(5),(0),(0),(0)] (by decide) i103
  have S:(fun j:Fin 5=>((![(3),(5),(3),(-3),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(1),(3/5),(-3/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i104:mixedIntCert 3 roots 39 ![(39),(-39),(-39),(-39),(-39)] (95) ![(39),(-20),(40),(-70)]:=by decide +kernel
theorem c104:rationalCert 3 roots (maskData 104) (newK 104) (newDual 104):=by
  change rationalCert 3 roots ![(1),(-1),(-1),(-1),(-1)] (95/39) ![(1),(-20/39),(40/39),(-70/39)]
  have H:=mixedIntCert_to_rat roots 39 ![(39),(-39),(-39),(-39),(-39)] (95) ![(39),(-20),(40),(-70)] (by decide) i104
  have S:(fun j:Fin 5=>((![(39),(-39),(-39),(-39),(-39)]:Fin 5→ℤ) j:ℚ)/((39:ℤ):ℚ))=(![(1),(-1),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(39),(-20),(40),(-70)]:Fin 4→ℤ) j:ℚ)/((39:ℤ):ℚ))=(![(1),(-20/39),(40/39),(-70/39)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((95:ℤ):ℚ)/((39:ℤ):ℚ)=(95/39:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i105:mixedIntCert 3 roots 1 ![(1),(-1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c105:rationalCert 3 roots (maskData 105) (newK 105) (newDual 105):=by
  change rationalCert 3 roots ![(1),(-1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(-1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i105
  have S:(fun j:Fin 5=>((![(1),(-1),(-1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(-1),(-1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i106:mixedIntCert 3 roots 21 ![(21),(-21),(-21),(21),(-21)] (55) ![(21),(-15),(25),(-40)]:=by decide +kernel
theorem c106:rationalCert 3 roots (maskData 106) (newK 106) (newDual 106):=by
  change rationalCert 3 roots ![(1),(-1),(-1),(1),(-1)] (55/21) ![(1),(-5/7),(25/21),(-40/21)]
  have H:=mixedIntCert_to_rat roots 21 ![(21),(-21),(-21),(21),(-21)] (55) ![(21),(-15),(25),(-40)] (by decide) i106
  have S:(fun j:Fin 5=>((![(21),(-21),(-21),(21),(-21)]:Fin 5→ℤ) j:ℚ)/((21:ℤ):ℚ))=(![(1),(-1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(21),(-15),(25),(-40)]:Fin 4→ℤ) j:ℚ)/((21:ℤ):ℚ))=(![(1),(-5/7),(25/21),(-40/21)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((55:ℤ):ℚ)/((21:ℤ):ℚ)=(55/21:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i107:mixedIntCert 3 roots 1 ![(1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c107:rationalCert 3 roots (maskData 107) (newK 107) (newDual 107):=by
  change rationalCert 3 roots ![(1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i107
  have S:(fun j:Fin 5=>((![(1),(-1),(-1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(-1),(-1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i108:mixedIntCert 3 roots 1 ![(1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c108:rationalCert 3 roots (maskData 108) (newK 108) (newDual 108):=by
  change rationalCert 3 roots ![(1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i108
  have S:(fun j:Fin 5=>((![(1),(-1),(1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(-1),(1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i109:mixedIntCert 3 roots 1 ![(1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c109:rationalCert 3 roots (maskData 109) (newK 109) (newDual 109):=by
  change rationalCert 3 roots ![(1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i109
  have S:(fun j:Fin 5=>((![(1),(-1),(1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(-1),(1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i110:mixedIntCert 3 roots 1 ![(1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c110:rationalCert 3 roots (maskData 110) (newK 110) (newDual 110):=by
  change rationalCert 3 roots ![(1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i110
  have S:(fun j:Fin 5=>((![(1),(-1),(1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(-1),(1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i111:mixedIntCert 3 roots 1 ![(1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c111:rationalCert 3 roots (maskData 111) (newK 111) (newDual 111):=by
  change rationalCert 3 roots ![(1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i111
  have S:(fun j:Fin 5=>((![(1),(-1),(1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(-1),(1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S4
