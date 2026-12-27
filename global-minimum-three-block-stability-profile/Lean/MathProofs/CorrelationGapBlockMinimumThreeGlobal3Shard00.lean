import MathProofs.CorrelationGapBlockMinimumThreeGlobal3Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S3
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


theorem i002:mixedIntCert 3 roots 24 ![(-24),(-24),(-24),(24),(-24)] (45) ![(9),(-5),(20),(-35)]:=by decide +kernel
theorem c002:rationalCert 3 roots (maskData 2) (newK 2) (newDual 2):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(1),(-1)] (15/8) ![(3/8),(-5/24),(5/6),(-35/24)]
  have H:=mixedIntCert_to_rat roots 24 ![(-24),(-24),(-24),(24),(-24)] (45) ![(9),(-5),(20),(-35)] (by decide) i002
  have S:(fun j:Fin 5=>((![(-24),(-24),(-24),(24),(-24)]:Fin 5→ℤ) j:ℚ)/((24:ℤ):ℚ))=(![(-1),(-1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(9),(-5),(20),(-35)]:Fin 4→ℤ) j:ℚ)/((24:ℤ):ℚ))=(![(3/8),(-5/24),(5/6),(-35/24)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((45:ℤ):ℚ)/((24:ℤ):ℚ)=(15/8:ℚ):=by norm_num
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


theorem i004:mixedIntCert 3 roots 48 ![(-48),(-48),(-24),(24),(-48)] (105) ![(9),(-5),(44),(-83)]:=by decide +kernel
theorem c004:rationalCert 3 roots (maskData 4) (newK 4) (newDual 4):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(-1)] (35/16) ![(3/16),(-5/48),(11/12),(-83/48)]
  have H:=mixedIntCert_to_rat roots 48 ![(-48),(-48),(-24),(24),(-48)] (105) ![(9),(-5),(44),(-83)] (by decide) i004
  have S:(fun j:Fin 5=>((![(-48),(-48),(-24),(24),(-48)]:Fin 5→ℤ) j:ℚ)/((48:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(9),(-5),(44),(-83)]:Fin 4→ℤ) j:ℚ)/((48:ℤ):ℚ))=(![(3/16),(-5/48),(11/12),(-83/48)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((105:ℤ):ℚ)/((48:ℤ):ℚ)=(35/16:ℚ):=by norm_num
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


theorem i008:mixedIntCert 3 roots 24 ![(-24),(-24),(-8),(24),(-24)] (45) ![(9),(-5),(20),(-35)]:=by decide +kernel
theorem c008:rationalCert 3 roots (maskData 8) (newK 8) (newDual 8):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(-1)] (15/8) ![(3/8),(-5/24),(5/6),(-35/24)]
  have H:=mixedIntCert_to_rat roots 24 ![(-24),(-24),(-8),(24),(-24)] (45) ![(9),(-5),(20),(-35)] (by decide) i008
  have S:(fun j:Fin 5=>((![(-24),(-24),(-8),(24),(-24)]:Fin 5→ℤ) j:ℚ)/((24:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(9),(-5),(20),(-35)]:Fin 4→ℤ) j:ℚ)/((24:ℤ):ℚ))=(![(3/8),(-5/24),(5/6),(-35/24)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((45:ℤ):ℚ)/((24:ℤ):ℚ)=(15/8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i009:mixedIntCert 3 roots 72 ![(-72),(-72),(-24),(72),(-24)] (45) ![(57),(-5),(20),(-35)]:=by decide +kernel
theorem c009:rationalCert 3 roots (maskData 9) (newK 9) (newDual 9):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(-1/3)] (5/8) ![(19/24),(-5/72),(5/18),(-35/72)]
  have H:=mixedIntCert_to_rat roots 72 ![(-72),(-72),(-24),(72),(-24)] (45) ![(57),(-5),(20),(-35)] (by decide) i009
  have S:(fun j:Fin 5=>((![(-72),(-72),(-24),(72),(-24)]:Fin 5→ℤ) j:ℚ)/((72:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(57),(-5),(20),(-35)]:Fin 4→ℤ) j:ℚ)/((72:ℤ):ℚ))=(![(19/24),(-5/72),(5/18),(-35/72)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((45:ℤ):ℚ)/((72:ℤ):ℚ)=(5/8:ℚ):=by norm_num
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
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S3
