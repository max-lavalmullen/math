import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S7
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i000:mixedIntCert 3 roots 11 ![(-11),(-11),(-11),(-11),(-11)] (-52) ![(173),(-135),(27),(64)]:=by decide +kernel
theorem c000:rationalCert 3 roots (maskData 0) (newK 0) (newDual 0):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(-1),(-1)] (-52/11) ![(173/11),(-135/11),(27/11),(64/11)]
  have H:=mixedIntCert_to_rat roots 11 ![(-11),(-11),(-11),(-11),(-11)] (-52) ![(173),(-135),(27),(64)] (by decide) i000
  have S:(fun j:Fin 5=>((![(-11),(-11),(-11),(-11),(-11)]:Fin 5→ℤ) j:ℚ)/((11:ℤ):ℚ))=(![(-1),(-1),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(173),(-135),(27),(64)]:Fin 4→ℤ) j:ℚ)/((11:ℤ):ℚ))=(![(173/11),(-135/11),(27/11),(64/11)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-52:ℤ):ℚ)/((11:ℤ):ℚ)=(-52/11:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i001:mixedIntCert 3 roots 1 ![(-1),(-1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c001:rationalCert 3 roots (maskData 1) (newK 1) (newDual 1):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i001
  have S:(fun j:Fin 5=>((![(-1),(-1),(-1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(-1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i002:mixedIntCert 3 roots 1297 ![(-1297),(-1297),(-1297),(1297),(-1297)] (-1534) ![(3403),(-3159),(1053),(1456)]:=by decide +kernel
theorem c002:rationalCert 3 roots (maskData 2) (newK 2) (newDual 2):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(1),(-1)] (-1534/1297) ![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]
  have H:=mixedIntCert_to_rat roots 1297 ![(-1297),(-1297),(-1297),(1297),(-1297)] (-1534) ![(3403),(-3159),(1053),(1456)] (by decide) i002
  have S:(fun j:Fin 5=>((![(-1297),(-1297),(-1297),(1297),(-1297)]:Fin 5→ℤ) j:ℚ)/((1297:ℤ):ℚ))=(![(-1),(-1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3403),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((1297:ℤ):ℚ))=(![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((1297:ℤ):ℚ)=(-1534/1297:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i003:mixedIntCert 3 roots 1 ![(-1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c003:rationalCert 3 roots (maskData 3) (newK 3) (newDual 3):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i003
  have S:(fun j:Fin 5=>((![(-1),(-1),(-1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(-1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i004:mixedIntCert 3 roots 5188 ![(-5188),(-5188),(-2594),(2594),(-5188)] (-7670) ![(15718),(-15795),(5265),(7280)]:=by decide +kernel
theorem c004:rationalCert 3 roots (maskData 4) (newK 4) (newDual 4):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(-1)] (-3835/2594) ![(7859/2594),(-15795/5188),(5265/5188),(1820/1297)]
  have H:=mixedIntCert_to_rat roots 5188 ![(-5188),(-5188),(-2594),(2594),(-5188)] (-7670) ![(15718),(-15795),(5265),(7280)] (by decide) i004
  have S:(fun j:Fin 5=>((![(-5188),(-5188),(-2594),(2594),(-5188)]:Fin 5→ℤ) j:ℚ)/((5188:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(15718),(-15795),(5265),(7280)]:Fin 4→ℤ) j:ℚ)/((5188:ℤ):ℚ))=(![(7859/2594),(-15795/5188),(5265/5188),(1820/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-7670:ℤ):ℚ)/((5188:ℤ):ℚ)=(-3835/2594:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i005:mixedIntCert 3 roots 5188 ![(-5188),(-5188),(-2594),(2594),(-2594)] (-4602) ![(11506),(-9477),(3159),(4368)]:=by decide +kernel
theorem c005:rationalCert 3 roots (maskData 5) (newK 5) (newDual 5):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(-1/2)] (-2301/2594) ![(5753/2594),(-9477/5188),(3159/5188),(1092/1297)]
  have H:=mixedIntCert_to_rat roots 5188 ![(-5188),(-5188),(-2594),(2594),(-2594)] (-4602) ![(11506),(-9477),(3159),(4368)] (by decide) i005
  have S:(fun j:Fin 5=>((![(-5188),(-5188),(-2594),(2594),(-2594)]:Fin 5→ℤ) j:ℚ)/((5188:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(11506),(-9477),(3159),(4368)]:Fin 4→ℤ) j:ℚ)/((5188:ℤ):ℚ))=(![(5753/2594),(-9477/5188),(3159/5188),(1092/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-4602:ℤ):ℚ)/((5188:ℤ):ℚ)=(-2301/2594:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i006:mixedIntCert 3 roots 2 ![(-2),(-2),(-1),(1),(1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c006:rationalCert 3 roots (maskData 6) (newK 6) (newDual 6):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-2),(-2),(-1),(1),(1)] (0) ![(2),(0),(0),(0)] (by decide) i006
  have S:(fun j:Fin 5=>((![(-2),(-2),(-1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i007:mixedIntCert 3 roots 2 ![(-2),(-2),(-1),(1),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c007:rationalCert 3 roots (maskData 7) (newK 7) (newDual 7):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-2),(-2),(-1),(1),(2)] (0) ![(2),(0),(0),(0)] (by decide) i007
  have S:(fun j:Fin 5=>((![(-2),(-2),(-1),(1),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i008:mixedIntCert 3 roots 3891 ![(-3891),(-3891),(-1297),(3891),(-3891)] (-4602) ![(10209),(-9477),(3159),(4368)]:=by decide +kernel
theorem c008:rationalCert 3 roots (maskData 8) (newK 8) (newDual 8):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(-1)] (-1534/1297) ![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]
  have H:=mixedIntCert_to_rat roots 3891 ![(-3891),(-3891),(-1297),(3891),(-3891)] (-4602) ![(10209),(-9477),(3159),(4368)] (by decide) i008
  have S:(fun j:Fin 5=>((![(-3891),(-3891),(-1297),(3891),(-3891)]:Fin 5→ℤ) j:ℚ)/((3891:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(10209),(-9477),(3159),(4368)]:Fin 4→ℤ) j:ℚ)/((3891:ℤ):ℚ))=(![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-4602:ℤ):ℚ)/((3891:ℤ):ℚ)=(-1534/1297:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i009:mixedIntCert 3 roots 3891 ![(-3891),(-3891),(-1297),(3891),(-1297)] (-1534) ![(5997),(-3159),(1053),(1456)]:=by decide +kernel
theorem c009:rationalCert 3 roots (maskData 9) (newK 9) (newDual 9):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(-1/3)] (-1534/3891) ![(1999/1297),(-1053/1297),(351/1297),(1456/3891)]
  have H:=mixedIntCert_to_rat roots 3891 ![(-3891),(-3891),(-1297),(3891),(-1297)] (-1534) ![(5997),(-3159),(1053),(1456)] (by decide) i009
  have S:(fun j:Fin 5=>((![(-3891),(-3891),(-1297),(3891),(-1297)]:Fin 5→ℤ) j:ℚ)/((3891:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5997),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((3891:ℤ):ℚ))=(![(1999/1297),(-1053/1297),(351/1297),(1456/3891)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((3891:ℤ):ℚ)=(-1534/3891:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i010:mixedIntCert 3 roots 3 ![(-3),(-3),(-1),(3),(1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c010:rationalCert 3 roots (maskData 10) (newK 10) (newDual 10):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-3),(-1),(3),(1)] (0) ![(3),(0),(0),(0)] (by decide) i010
  have S:(fun j:Fin 5=>((![(-3),(-3),(-1),(3),(1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i011:mixedIntCert 3 roots 3 ![(-3),(-3),(-1),(3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c011:rationalCert 3 roots (maskData 11) (newK 11) (newDual 11):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-3),(-1),(3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i011
  have S:(fun j:Fin 5=>((![(-3),(-3),(-1),(3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i012:mixedIntCert 3 roots 1 ![(-1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c012:rationalCert 3 roots (maskData 12) (newK 12) (newDual 12):=by
  change rationalCert 3 roots ![(-1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i012
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i013:mixedIntCert 3 roots 1 ![(-1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c013:rationalCert 3 roots (maskData 13) (newK 13) (newDual 13):=by
  change rationalCert 3 roots ![(-1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i013
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i014:mixedIntCert 3 roots 1 ![(-1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c014:rationalCert 3 roots (maskData 14) (newK 14) (newDual 14):=by
  change rationalCert 3 roots ![(-1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i014
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i015:mixedIntCert 3 roots 1 ![(-1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c015:rationalCert 3 roots (maskData 15) (newK 15) (newDual 15):=by
  change rationalCert 3 roots ![(-1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i015
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S7
