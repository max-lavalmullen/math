import MathProofs.CorrelationGapBlockMinimumThreeGlobal8Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i096:mixedIntCert 3 roots 6485 ![(3891),(-3891),(-6485),(-3891),(-6485)] (-9204) ![(19121),(-18954),(6318),(8736)]:=by decide +kernel
theorem c096:rationalCert 3 roots (maskData 96) (newK 96) (newDual 96):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(-1)] (-9204/6485) ![(19121/6485),(-18954/6485),(6318/6485),(8736/6485)]
  have H:=mixedIntCert_to_rat roots 6485 ![(3891),(-3891),(-6485),(-3891),(-6485)] (-9204) ![(19121),(-18954),(6318),(8736)] (by decide) i096
  have S:(fun j:Fin 5=>((![(3891),(-3891),(-6485),(-3891),(-6485)]:Fin 5→ℤ) j:ℚ)/((6485:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(19121),(-18954),(6318),(8736)]:Fin 4→ℤ) j:ℚ)/((6485:ℤ):ℚ))=(![(19121/6485),(-18954/6485),(6318/6485),(8736/6485)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-9204:ℤ):ℚ)/((6485:ℤ):ℚ)=(-9204/6485:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i097:mixedIntCert 3 roots 6485 ![(3891),(-3891),(-6485),(-3891),(-3891)] (-6136) ![(14909),(-12636),(4212),(5824)]:=by decide +kernel
theorem c097:rationalCert 3 roots (maskData 97) (newK 97) (newDual 97):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(-3/5)] (-6136/6485) ![(14909/6485),(-12636/6485),(4212/6485),(5824/6485)]
  have H:=mixedIntCert_to_rat roots 6485 ![(3891),(-3891),(-6485),(-3891),(-3891)] (-6136) ![(14909),(-12636),(4212),(5824)] (by decide) i097
  have S:(fun j:Fin 5=>((![(3891),(-3891),(-6485),(-3891),(-3891)]:Fin 5→ℤ) j:ℚ)/((6485:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(-3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(14909),(-12636),(4212),(5824)]:Fin 4→ℤ) j:ℚ)/((6485:ℤ):ℚ))=(![(14909/6485),(-12636/6485),(4212/6485),(5824/6485)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-6136:ℤ):ℚ)/((6485:ℤ):ℚ)=(-6136/6485:ℚ):=by norm_num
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


theorem i104:mixedIntCert 3 roots 1297 ![(1297),(-1297),(-1297),(-1297),(-1297)] (-1534) ![(3403),(-3159),(1053),(1456)]:=by decide +kernel
theorem c104:rationalCert 3 roots (maskData 104) (newK 104) (newDual 104):=by
  change rationalCert 3 roots ![(1),(-1),(-1),(-1),(-1)] (-1534/1297) ![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]
  have H:=mixedIntCert_to_rat roots 1297 ![(1297),(-1297),(-1297),(-1297),(-1297)] (-1534) ![(3403),(-3159),(1053),(1456)] (by decide) i104
  have S:(fun j:Fin 5=>((![(1297),(-1297),(-1297),(-1297),(-1297)]:Fin 5→ℤ) j:ℚ)/((1297:ℤ):ℚ))=(![(1),(-1),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3403),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((1297:ℤ):ℚ))=(![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((1297:ℤ):ℚ)=(-1534/1297:ℚ):=by norm_num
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


theorem i106:mixedIntCert 3 roots 1297 ![(1297),(-1297),(-1297),(1297),(-1297)] (-1534) ![(3403),(-3159),(1053),(1456)]:=by decide +kernel
theorem c106:rationalCert 3 roots (maskData 106) (newK 106) (newDual 106):=by
  change rationalCert 3 roots ![(1),(-1),(-1),(1),(-1)] (-1534/1297) ![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]
  have H:=mixedIntCert_to_rat roots 1297 ![(1297),(-1297),(-1297),(1297),(-1297)] (-1534) ![(3403),(-3159),(1053),(1456)] (by decide) i106
  have S:(fun j:Fin 5=>((![(1297),(-1297),(-1297),(1297),(-1297)]:Fin 5→ℤ) j:ℚ)/((1297:ℤ):ℚ))=(![(1),(-1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3403),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((1297:ℤ):ℚ))=(![(3403/1297),(-3159/1297),(1053/1297),(1456/1297)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((1297:ℤ):ℚ)=(-1534/1297:ℚ):=by norm_num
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
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
