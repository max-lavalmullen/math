import MathProofs.CorrelationGapBlockMinimumThreeGlobal8Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i112:mixedIntCert 3 roots 2594 ![(2594),(-1297),(-2594),(-1297),(-2594)] (-3068) ![(6806),(-6318),(2106),(2912)]:=by decide +kernel
theorem c112:rationalCert 3 roots (maskData 112) (newK 112) (newDual 112):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(-1)] (-1534/1297) ![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]
  have H:=mixedIntCert_to_rat roots 2594 ![(2594),(-1297),(-2594),(-1297),(-2594)] (-3068) ![(6806),(-6318),(2106),(2912)] (by decide) i112
  have S:(fun j:Fin 5=>((![(2594),(-1297),(-2594),(-1297),(-2594)]:Fin 5→ℤ) j:ℚ)/((2594:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(6806),(-6318),(2106),(2912)]:Fin 4→ℤ) j:ℚ)/((2594:ℤ):ℚ))=(![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-3068:ℤ):ℚ)/((2594:ℤ):ℚ)=(-1534/1297:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i113:mixedIntCert 3 roots 2594 ![(2594),(-1297),(-2594),(-1297),(-1297)] (-1534) ![(4700),(-3159),(1053),(1456)]:=by decide +kernel
theorem c113:rationalCert 3 roots (maskData 113) (newK 113) (newDual 113):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(-1/2)] (-767/1297) ![(2350/1297),(-3159/2594),(1053/2594),(728/1297)]
  have H:=mixedIntCert_to_rat roots 2594 ![(2594),(-1297),(-2594),(-1297),(-1297)] (-1534) ![(4700),(-3159),(1053),(1456)] (by decide) i113
  have S:(fun j:Fin 5=>((![(2594),(-1297),(-2594),(-1297),(-1297)]:Fin 5→ℤ) j:ℚ)/((2594:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(4700),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((2594:ℤ):ℚ))=(![(2350/1297),(-3159/2594),(1053/2594),(728/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((2594:ℤ):ℚ)=(-767/1297:ℚ):=by norm_num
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


theorem i116:mixedIntCert 3 roots 3891 ![(3891),(-1297),(-3891),(-3891),(-3891)] (-4602) ![(10209),(-9477),(3159),(4368)]:=by decide +kernel
theorem c116:rationalCert 3 roots (maskData 116) (newK 116) (newDual 116):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(-1)] (-1534/1297) ![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]
  have H:=mixedIntCert_to_rat roots 3891 ![(3891),(-1297),(-3891),(-3891),(-3891)] (-4602) ![(10209),(-9477),(3159),(4368)] (by decide) i116
  have S:(fun j:Fin 5=>((![(3891),(-1297),(-3891),(-3891),(-3891)]:Fin 5→ℤ) j:ℚ)/((3891:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(10209),(-9477),(3159),(4368)]:Fin 4→ℤ) j:ℚ)/((3891:ℤ):ℚ))=(![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-4602:ℤ):ℚ)/((3891:ℤ):ℚ)=(-1534/1297:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i117:mixedIntCert 3 roots 3891 ![(3891),(-1297),(-3891),(-3891),(-1297)] (-1534) ![(5997),(-3159),(1053),(1456)]:=by decide +kernel
theorem c117:rationalCert 3 roots (maskData 117) (newK 117) (newDual 117):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(-1/3)] (-1534/3891) ![(1999/1297),(-1053/1297),(351/1297),(1456/3891)]
  have H:=mixedIntCert_to_rat roots 3891 ![(3891),(-1297),(-3891),(-3891),(-1297)] (-1534) ![(5997),(-3159),(1053),(1456)] (by decide) i117
  have S:(fun j:Fin 5=>((![(3891),(-1297),(-3891),(-3891),(-1297)]:Fin 5→ℤ) j:ℚ)/((3891:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5997),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((3891:ℤ):ℚ))=(![(1999/1297),(-1053/1297),(351/1297),(1456/3891)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((3891:ℤ):ℚ)=(-1534/3891:ℚ):=by norm_num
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
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
