import MathProofs.CorrelationGapBlockMinimumThreeGlobal6Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S6
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i112:mixedIntCert 3 roots 848 ![(848),(-424),(-848),(-424),(-848)] (-826) ![(1982),(-1701),(567),(784)]:=by decide +kernel
theorem c112:rationalCert 3 roots (maskData 112) (newK 112) (newDual 112):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(-1)] (-413/424) ![(991/424),(-1701/848),(567/848),(49/53)]
  have H:=mixedIntCert_to_rat roots 848 ![(848),(-424),(-848),(-424),(-848)] (-826) ![(1982),(-1701),(567),(784)] (by decide) i112
  have S:(fun j:Fin 5=>((![(848),(-424),(-848),(-424),(-848)]:Fin 5→ℤ) j:ℚ)/((848:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1982),(-1701),(567),(784)]:Fin 4→ℤ) j:ℚ)/((848:ℤ):ℚ))=(![(991/424),(-1701/848),(567/848),(49/53)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-826:ℤ):ℚ)/((848:ℤ):ℚ)=(-413/424:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i113:mixedIntCert 3 roots 1696 ![(1696),(-848),(-1696),(-848),(-848)] (-590) ![(2506),(-1215),(405),(560)]:=by decide +kernel
theorem c113:rationalCert 3 roots (maskData 113) (newK 113) (newDual 113):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(-1/2)] (-295/848) ![(1253/848),(-1215/1696),(405/1696),(35/106)]
  have H:=mixedIntCert_to_rat roots 1696 ![(1696),(-848),(-1696),(-848),(-848)] (-590) ![(2506),(-1215),(405),(560)] (by decide) i113
  have S:(fun j:Fin 5=>((![(1696),(-848),(-1696),(-848),(-848)]:Fin 5→ℤ) j:ℚ)/((1696:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2506),(-1215),(405),(560)]:Fin 4→ℤ) j:ℚ)/((1696:ℤ):ℚ))=(![(1253/848),(-1215/1696),(405/1696),(35/106)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-590:ℤ):ℚ)/((1696:ℤ):ℚ)=(-295/848:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i114:mixedIntCert 3 roots 2 ![(2),(-1),(-2),(-1),(1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c114:rationalCert 3 roots (maskData 114) (newK 114) (newDual 114):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(2),(-1),(-2),(-1),(1)] (0) ![(2),(0),(0),(0)] (by decide) i114
  have S:(fun j:Fin 5=>((![(2),(-1),(-2),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i115:mixedIntCert 3 roots 2 ![(2),(-1),(-2),(-1),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c115:rationalCert 3 roots (maskData 115) (newK 115) (newDual 115):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(2),(-1),(-2),(-1),(2)] (0) ![(2),(0),(0),(0)] (by decide) i115
  have S:(fun j:Fin 5=>((![(2),(-1),(-2),(-1),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i116:mixedIntCert 3 roots 2544 ![(2544),(-848),(-2544),(-2544),(-2544)] (-2478) ![(5946),(-5103),(1701),(2352)]:=by decide +kernel
theorem c116:rationalCert 3 roots (maskData 116) (newK 116) (newDual 116):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(-1)] (-413/424) ![(991/424),(-1701/848),(567/848),(49/53)]
  have H:=mixedIntCert_to_rat roots 2544 ![(2544),(-848),(-2544),(-2544),(-2544)] (-2478) ![(5946),(-5103),(1701),(2352)] (by decide) i116
  have S:(fun j:Fin 5=>((![(2544),(-848),(-2544),(-2544),(-2544)]:Fin 5→ℤ) j:ℚ)/((2544:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5946),(-5103),(1701),(2352)]:Fin 4→ℤ) j:ℚ)/((2544:ℤ):ℚ))=(![(991/424),(-1701/848),(567/848),(49/53)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-2478:ℤ):ℚ)/((2544:ℤ):ℚ)=(-413/424:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i117:mixedIntCert 3 roots 2544 ![(2544),(-848),(-2544),(-2544),(-848)] (-354) ![(3030),(-729),(243),(336)]:=by decide +kernel
theorem c117:rationalCert 3 roots (maskData 117) (newK 117) (newDual 117):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(-1/3)] (-59/424) ![(505/424),(-243/848),(81/848),(7/53)]
  have H:=mixedIntCert_to_rat roots 2544 ![(2544),(-848),(-2544),(-2544),(-848)] (-354) ![(3030),(-729),(243),(336)] (by decide) i117
  have S:(fun j:Fin 5=>((![(2544),(-848),(-2544),(-2544),(-848)]:Fin 5→ℤ) j:ℚ)/((2544:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3030),(-729),(243),(336)]:Fin 4→ℤ) j:ℚ)/((2544:ℤ):ℚ))=(![(505/424),(-243/848),(81/848),(7/53)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-354:ℤ):ℚ)/((2544:ℤ):ℚ)=(-59/424:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i118:mixedIntCert 3 roots 3 ![(3),(-1),(-3),(-3),(1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c118:rationalCert 3 roots (maskData 118) (newK 118) (newDual 118):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(-1),(-3),(-3),(1)] (0) ![(3),(0),(0),(0)] (by decide) i118
  have S:(fun j:Fin 5=>((![(3),(-1),(-3),(-3),(1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i119:mixedIntCert 3 roots 3 ![(3),(-1),(-3),(-3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c119:rationalCert 3 roots (maskData 119) (newK 119) (newDual 119):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(-1),(-3),(-3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i119
  have S:(fun j:Fin 5=>((![(3),(-1),(-3),(-3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i120:mixedIntCert 3 roots 1 ![(1),(0),(0),(1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c120:rationalCert 3 roots (maskData 120) (newK 120) (newDual 120):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(0),(0),(1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i120
  have S:(fun j:Fin 5=>((![(1),(0),(0),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i121:mixedIntCert 3 roots 1 ![(1),(0),(0),(1),(0)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c121:rationalCert 3 roots (maskData 121) (newK 121) (newDual 121):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(0)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(0),(0),(1),(0)] (0) ![(1),(0),(0),(0)] (by decide) i121
  have S:(fun j:Fin 5=>((![(1),(0),(0),(1),(0)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(1),(0)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i122:mixedIntCert 3 roots 1 ![(1),(0),(0),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c122:rationalCert 3 roots (maskData 122) (newK 122) (newDual 122):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(0),(0),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i122
  have S:(fun j:Fin 5=>((![(1),(0),(0),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i123:mixedIntCert 3 roots 7 ![(7),(1),(-1),(1),(-7)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c123:rationalCert 3 roots (maskData 123) (newK 123) (newDual 123):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(7),(1),(-1),(1),(-7)] (0) ![(7),(0),(0),(0)] (by decide) i123
  have S:(fun j:Fin 5=>((![(7),(1),(-1),(1),(-7)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(1/7),(-1/7),(1/7),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i124:mixedIntCert 3 roots 7 ![(7),(1),(-1),(1),(-1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c124:rationalCert 3 roots (maskData 124) (newK 124) (newDual 124):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(-1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(7),(1),(-1),(1),(-1)] (0) ![(7),(0),(0),(0)] (by decide) i124
  have S:(fun j:Fin 5=>((![(7),(1),(-1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(1/7),(-1/7),(1/7),(-1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i125:mixedIntCert 3 roots 7 ![(7),(1),(-1),(1),(1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c125:rationalCert 3 roots (maskData 125) (newK 125) (newDual 125):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(7),(1),(-1),(1),(1)] (0) ![(7),(0),(0),(0)] (by decide) i125
  have S:(fun j:Fin 5=>((![(7),(1),(-1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(1/7),(-1/7),(1/7),(1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i126:mixedIntCert 3 roots 7 ![(7),(1),(-1),(1),(7)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c126:rationalCert 3 roots (maskData 126) (newK 126) (newDual 126):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(7),(1),(-1),(1),(7)] (0) ![(7),(0),(0),(0)] (by decide) i126
  have S:(fun j:Fin 5=>((![(7),(1),(-1),(1),(7)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(1/7),(-1/7),(1/7),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i127:mixedIntCert 3 roots 5 ![(5),(1),(-1),(-1),(-5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c127:rationalCert 3 roots (maskData 127) (newK 127) (newDual 127):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(5),(1),(-1),(-1),(-5)] (0) ![(5),(0),(0),(0)] (by decide) i127
  have S:(fun j:Fin 5=>((![(5),(1),(-1),(-1),(-5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(1/5),(-1/5),(-1/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S6
