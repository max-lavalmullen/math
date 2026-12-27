import MathProofs.CorrelationGapBlockMinimumThreeGlobal8Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i016:mixedIntCert 3 roots 3 ![(-3),(-1),(1),(3),(-3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c016:rationalCert 3 roots (maskData 16) (newK 16) (newDual 16):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-1),(1),(3),(-3)] (0) ![(3),(0),(0),(0)] (by decide) i016
  have S:(fun j:Fin 5=>((![(-3),(-1),(1),(3),(-3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1/3),(1/3),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i017:mixedIntCert 3 roots 3 ![(-3),(-1),(1),(3),(-1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c017:rationalCert 3 roots (maskData 17) (newK 17) (newDual 17):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(-1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-1),(1),(3),(-1)] (0) ![(3),(0),(0),(0)] (by decide) i017
  have S:(fun j:Fin 5=>((![(-3),(-1),(1),(3),(-1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1/3),(1/3),(1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i018:mixedIntCert 3 roots 3 ![(-3),(-1),(1),(3),(1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c018:rationalCert 3 roots (maskData 18) (newK 18) (newDual 18):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-1),(1),(3),(1)] (0) ![(3),(0),(0),(0)] (by decide) i018
  have S:(fun j:Fin 5=>((![(-3),(-1),(1),(3),(1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1/3),(1/3),(1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i019:mixedIntCert 3 roots 3 ![(-3),(-1),(1),(3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c019:rationalCert 3 roots (maskData 19) (newK 19) (newDual 19):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-1),(1),(3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i019
  have S:(fun j:Fin 5=>((![(-3),(-1),(1),(3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1/3),(1/3),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i020:mixedIntCert 3 roots 6485 ![(-6485),(-1297),(1297),(1297),(-6485)] (-1534) ![(8591),(-3159),(1053),(1456)]:=by decide +kernel
theorem c020:rationalCert 3 roots (maskData 20) (newK 20) (newDual 20):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(-1)] (-1534/6485) ![(8591/6485),(-3159/6485),(1053/6485),(1456/6485)]
  have H:=mixedIntCert_to_rat roots 6485 ![(-6485),(-1297),(1297),(1297),(-6485)] (-1534) ![(8591),(-3159),(1053),(1456)] (by decide) i020
  have S:(fun j:Fin 5=>((![(-6485),(-1297),(1297),(1297),(-6485)]:Fin 5→ℤ) j:ℚ)/((6485:ℤ):ℚ))=(![(-1),(-1/5),(1/5),(1/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(8591),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((6485:ℤ):ℚ))=(![(8591/6485),(-3159/6485),(1053/6485),(1456/6485)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((6485:ℤ):ℚ)=(-1534/6485:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i021:mixedIntCert 3 roots 5 ![(-5),(-1),(1),(1),(-1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c021:rationalCert 3 roots (maskData 21) (newK 21) (newDual 21):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(-1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-5),(-1),(1),(1),(-1)] (0) ![(5),(0),(0),(0)] (by decide) i021
  have S:(fun j:Fin 5=>((![(-5),(-1),(1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1),(-1/5),(1/5),(1/5),(-1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i022:mixedIntCert 3 roots 5 ![(-5),(-1),(1),(1),(1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c022:rationalCert 3 roots (maskData 22) (newK 22) (newDual 22):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-5),(-1),(1),(1),(1)] (0) ![(5),(0),(0),(0)] (by decide) i022
  have S:(fun j:Fin 5=>((![(-5),(-1),(1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1),(-1/5),(1/5),(1/5),(1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i023:mixedIntCert 3 roots 5 ![(-5),(-1),(1),(1),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c023:rationalCert 3 roots (maskData 23) (newK 23) (newDual 23):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-5),(-1),(1),(1),(5)] (0) ![(5),(0),(0),(0)] (by decide) i023
  have S:(fun j:Fin 5=>((![(-5),(-1),(1),(1),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1),(-1/5),(1/5),(1/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i024:mixedIntCert 3 roots 9079 ![(-9079),(-1297),(1297),(-1297),(-9079)] (-3068) ![(13291),(-6318),(2106),(2912)]:=by decide +kernel
theorem c024:rationalCert 3 roots (maskData 24) (newK 24) (newDual 24):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(-1)] (-3068/9079) ![(13291/9079),(-6318/9079),(2106/9079),(416/1297)]
  have H:=mixedIntCert_to_rat roots 9079 ![(-9079),(-1297),(1297),(-1297),(-9079)] (-3068) ![(13291),(-6318),(2106),(2912)] (by decide) i024
  have S:(fun j:Fin 5=>((![(-9079),(-1297),(1297),(-1297),(-9079)]:Fin 5→ℤ) j:ℚ)/((9079:ℤ):ℚ))=(![(-1),(-1/7),(1/7),(-1/7),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(13291),(-6318),(2106),(2912)]:Fin 4→ℤ) j:ℚ)/((9079:ℤ):ℚ))=(![(13291/9079),(-6318/9079),(2106/9079),(416/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-3068:ℤ):ℚ)/((9079:ℤ):ℚ)=(-3068/9079:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i025:mixedIntCert 3 roots 7 ![(-7),(-1),(1),(-1),(-1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c025:rationalCert 3 roots (maskData 25) (newK 25) (newDual 25):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(-1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(-7),(-1),(1),(-1),(-1)] (0) ![(7),(0),(0),(0)] (by decide) i025
  have S:(fun j:Fin 5=>((![(-7),(-1),(1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(-1),(-1/7),(1/7),(-1/7),(-1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i026:mixedIntCert 3 roots 7 ![(-7),(-1),(1),(-1),(1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c026:rationalCert 3 roots (maskData 26) (newK 26) (newDual 26):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(-7),(-1),(1),(-1),(1)] (0) ![(7),(0),(0),(0)] (by decide) i026
  have S:(fun j:Fin 5=>((![(-7),(-1),(1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(-1),(-1/7),(1/7),(-1/7),(1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i027:mixedIntCert 3 roots 7 ![(-7),(-1),(1),(-1),(7)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c027:rationalCert 3 roots (maskData 27) (newK 27) (newDual 27):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(-7),(-1),(1),(-1),(7)] (0) ![(7),(0),(0),(0)] (by decide) i027
  have S:(fun j:Fin 5=>((![(-7),(-1),(1),(-1),(7)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(-1),(-1/7),(1/7),(-1/7),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i028:mixedIntCert 3 roots 2594 ![(-2594),(0),(0),(-2594),(-2594)] (-1534) ![(4700),(-3159),(1053),(1456)]:=by decide +kernel
theorem c028:rationalCert 3 roots (maskData 28) (newK 28) (newDual 28):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(-1)] (-767/1297) ![(2350/1297),(-3159/2594),(1053/2594),(728/1297)]
  have H:=mixedIntCert_to_rat roots 2594 ![(-2594),(0),(0),(-2594),(-2594)] (-1534) ![(4700),(-3159),(1053),(1456)] (by decide) i028
  have S:(fun j:Fin 5=>((![(-2594),(0),(0),(-2594),(-2594)]:Fin 5→ℤ) j:ℚ)/((2594:ℤ):ℚ))=(![(-1),(0),(0),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(4700),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((2594:ℤ):ℚ))=(![(2350/1297),(-3159/2594),(1053/2594),(728/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((2594:ℤ):ℚ)=(-767/1297:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i029:mixedIntCert 3 roots 1 ![(-1),(0),(0),(-1),(0)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c029:rationalCert 3 roots (maskData 29) (newK 29) (newDual 29):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(0)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(0),(0),(-1),(0)] (0) ![(1),(0),(0),(0)] (by decide) i029
  have S:(fun j:Fin 5=>((![(-1),(0),(0),(-1),(0)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(0),(0),(-1),(0)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i030:mixedIntCert 3 roots 1 ![(-1),(0),(0),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c030:rationalCert 3 roots (maskData 30) (newK 30) (newDual 30):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(0),(0),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i030
  have S:(fun j:Fin 5=>((![(-1),(0),(0),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(0),(0),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i031:mixedIntCert 3 roots 3 ![(-3),(1),(3),(3),(-3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c031:rationalCert 3 roots (maskData 31) (newK 31) (newDual 31):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(1),(3),(3),(-3)] (0) ![(3),(0),(0),(0)] (by decide) i031
  have S:(fun j:Fin 5=>((![(-3),(1),(3),(3),(-3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(1/3),(1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
