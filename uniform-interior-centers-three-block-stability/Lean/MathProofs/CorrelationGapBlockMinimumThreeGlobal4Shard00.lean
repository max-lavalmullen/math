import MathProofs.CorrelationGapBlockMinimumThreeGlobal4Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S4
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i000:mixedIntCert 3 roots 3 ![(-3),(-3),(-3),(-3),(-3)] (10) ![(-1),(0),(4),(-8)]:=by decide +kernel
theorem c000:rationalCert 3 roots (maskData 0) (newK 0) (newDual 0):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(-1),(-1)] (10/3) ![(-1/3),(0),(4/3),(-8/3)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-3),(-3),(-3),(-3)] (10) ![(-1),(0),(4),(-8)] (by decide) i000
  have S:(fun j:Fin 5=>((![(-3),(-3),(-3),(-3),(-3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(-1),(0),(4),(-8)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1/3),(0),(4/3),(-8/3)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((10:ℤ):ℚ)/((3:ℤ):ℚ)=(10/3:ℚ):=by norm_num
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


theorem i002:mixedIntCert 3 roots 9 ![(-9),(-9),(-9),(9),(-9)] (20) ![(0),(0),(9),(-17)]:=by decide +kernel
theorem c002:rationalCert 3 roots (maskData 2) (newK 2) (newDual 2):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(1),(-1)] (20/9) ![(0),(0),(1),(-17/9)]
  have H:=mixedIntCert_to_rat roots 9 ![(-9),(-9),(-9),(9),(-9)] (20) ![(0),(0),(9),(-17)] (by decide) i002
  have S:(fun j:Fin 5=>((![(-9),(-9),(-9),(9),(-9)]:Fin 5→ℤ) j:ℚ)/((9:ℤ):ℚ))=(![(-1),(-1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(0),(0),(9),(-17)]:Fin 4→ℤ) j:ℚ)/((9:ℤ):ℚ))=(![(0),(0),(1),(-17/9)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((20:ℤ):ℚ)/((9:ℤ):ℚ)=(20/9:ℚ):=by norm_num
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


theorem i004:mixedIntCert 3 roots 36 ![(-36),(-36),(-18),(18),(-36)] (85) ![(0),(0),(36),(-70)]:=by decide +kernel
theorem c004:rationalCert 3 roots (maskData 4) (newK 4) (newDual 4):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(-1)] (85/36) ![(0),(0),(1),(-35/18)]
  have H:=mixedIntCert_to_rat roots 36 ![(-36),(-36),(-18),(18),(-36)] (85) ![(0),(0),(36),(-70)] (by decide) i004
  have S:(fun j:Fin 5=>((![(-36),(-36),(-18),(18),(-36)]:Fin 5→ℤ) j:ℚ)/((36:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(0),(0),(36),(-70)]:Fin 4→ℤ) j:ℚ)/((36:ℤ):ℚ))=(![(0),(0),(1),(-35/18)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((85:ℤ):ℚ)/((36:ℤ):ℚ)=(85/36:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i005:mixedIntCert 3 roots 4 ![(-4),(-4),(-2),(2),(-2)] (5) ![(2),(0),(2),(-4)]:=by decide +kernel
theorem c005:rationalCert 3 roots (maskData 5) (newK 5) (newDual 5):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(-1/2)] (5/4) ![(1/2),(0),(1/2),(-1)]
  have H:=mixedIntCert_to_rat roots 4 ![(-4),(-4),(-2),(2),(-2)] (5) ![(2),(0),(2),(-4)] (by decide) i005
  have S:(fun j:Fin 5=>((![(-4),(-4),(-2),(2),(-2)]:Fin 5→ℤ) j:ℚ)/((4:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(2),(-4)]:Fin 4→ℤ) j:ℚ)/((4:ℤ):ℚ))=(![(1/2),(0),(1/2),(-1)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((5:ℤ):ℚ)/((4:ℤ):ℚ)=(5/4:ℚ):=by norm_num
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


theorem i008:mixedIntCert 3 roots 9 ![(-9),(-9),(-3),(9),(-9)] (20) ![(0),(0),(9),(-17)]:=by decide +kernel
theorem c008:rationalCert 3 roots (maskData 8) (newK 8) (newDual 8):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(-1)] (20/9) ![(0),(0),(1),(-17/9)]
  have H:=mixedIntCert_to_rat roots 9 ![(-9),(-9),(-3),(9),(-9)] (20) ![(0),(0),(9),(-17)] (by decide) i008
  have S:(fun j:Fin 5=>((![(-9),(-9),(-3),(9),(-9)]:Fin 5→ℤ) j:ℚ)/((9:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(0),(0),(9),(-17)]:Fin 4→ℤ) j:ℚ)/((9:ℤ):ℚ))=(![(0),(0),(1),(-17/9)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((20:ℤ):ℚ)/((9:ℤ):ℚ)=(20/9:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i009:mixedIntCert 3 roots 27 ![(-27),(-27),(-9),(27),(-9)] (20) ![(18),(0),(9),(-17)]:=by decide +kernel
theorem c009:rationalCert 3 roots (maskData 9) (newK 9) (newDual 9):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(-1/3)] (20/27) ![(2/3),(0),(1/3),(-17/27)]
  have H:=mixedIntCert_to_rat roots 27 ![(-27),(-27),(-9),(27),(-9)] (20) ![(18),(0),(9),(-17)] (by decide) i009
  have S:(fun j:Fin 5=>((![(-27),(-27),(-9),(27),(-9)]:Fin 5→ℤ) j:ℚ)/((27:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(18),(0),(9),(-17)]:Fin 4→ℤ) j:ℚ)/((27:ℤ):ℚ))=(![(2/3),(0),(1/3),(-17/27)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((20:ℤ):ℚ)/((27:ℤ):ℚ)=(20/27:ℚ):=by norm_num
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
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S4
