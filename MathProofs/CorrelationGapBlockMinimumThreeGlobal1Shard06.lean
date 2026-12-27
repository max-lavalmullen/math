import MathProofs.CorrelationGapBlockMinimumThreeGlobal1Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S1
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i096:mixedIntCert 3 roots 635 ![(381),(-381),(-635),(-381),(-635)] (1528) ![(381),(-188),(630),(-1166)]:=by decide +kernel
theorem c096:rationalCert 3 roots (maskData 96) (newK 96) (newDual 96):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(-1)] (1528/635) ![(3/5),(-188/635),(126/127),(-1166/635)]
  have H:=mixedIntCert_to_rat roots 635 ![(381),(-381),(-635),(-381),(-635)] (1528) ![(381),(-188),(630),(-1166)] (by decide) i096
  have S:(fun j:Fin 5=>((![(381),(-381),(-635),(-381),(-635)]:Fin 5→ℤ) j:ℚ)/((635:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(381),(-188),(630),(-1166)]:Fin 4→ℤ) j:ℚ)/((635:ℤ):ℚ))=(![(3/5),(-188/635),(126/127),(-1166/635)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1528:ℤ):ℚ)/((635:ℤ):ℚ)=(1528/635:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i097:mixedIntCert 3 roots 635 ![(381),(-381),(-635),(-381),(-381)] (1224) ![(381),(-124),(502),(-942)]:=by decide +kernel
theorem c097:rationalCert 3 roots (maskData 97) (newK 97) (newDual 97):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(-3/5)] (1224/635) ![(3/5),(-124/635),(502/635),(-942/635)]
  have H:=mixedIntCert_to_rat roots 635 ![(381),(-381),(-635),(-381),(-381)] (1224) ![(381),(-124),(502),(-942)] (by decide) i097
  have S:(fun j:Fin 5=>((![(381),(-381),(-635),(-381),(-381)]:Fin 5→ℤ) j:ℚ)/((635:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(-3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(381),(-124),(502),(-942)]:Fin 4→ℤ) j:ℚ)/((635:ℤ):ℚ))=(![(3/5),(-124/635),(502/635),(-942/635)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1224:ℤ):ℚ)/((635:ℤ):ℚ)=(1224/635:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i098:mixedIntCert 3 roots 205 ![(123),(-123),(-205),(-123),(123)] (120) ![(157),(0),(48),(-96)]:=by decide +kernel
theorem c098:rationalCert 3 roots (maskData 98) (newK 98) (newDual 98):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(3/5)] (24/41) ![(157/205),(0),(48/205),(-96/205)]
  have H:=mixedIntCert_to_rat roots 205 ![(123),(-123),(-205),(-123),(123)] (120) ![(157),(0),(48),(-96)] (by decide) i098
  have S:(fun j:Fin 5=>((![(123),(-123),(-205),(-123),(123)]:Fin 5→ℤ) j:ℚ)/((205:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(157),(0),(48),(-96)]:Fin 4→ℤ) j:ℚ)/((205:ℤ):ℚ))=(![(157/205),(0),(48/205),(-96/205)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((120:ℤ):ℚ)/((205:ℤ):ℚ)=(24/41:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i099:mixedIntCert 3 roots 5 ![(3),(-3),(-5),(-3),(5)] (8) ![(3),(0),(2),(-4)]:=by decide +kernel
theorem c099:rationalCert 3 roots (maskData 99) (newK 99) (newDual 99):=by
  change rationalCert 3 roots ![(3/5),(-3/5),(-1),(-3/5),(1)] (8/5) ![(3/5),(0),(2/5),(-4/5)]
  have H:=mixedIntCert_to_rat roots 5 ![(3),(-3),(-5),(-3),(5)] (8) ![(3),(0),(2),(-4)] (by decide) i099
  have S:(fun j:Fin 5=>((![(3),(-3),(-5),(-3),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(-3/5),(-1),(-3/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(2),(-4)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(0),(2/5),(-4/5)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((8:ℤ):ℚ)/((5:ℤ):ℚ)=(8/5:ℚ):=by norm_num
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


theorem i104:mixedIntCert 3 roots 127 ![(127),(-127),(-127),(-127),(-127)] (304) ![(127),(-64),(128),(-224)]:=by decide +kernel
theorem c104:rationalCert 3 roots (maskData 104) (newK 104) (newDual 104):=by
  change rationalCert 3 roots ![(1),(-1),(-1),(-1),(-1)] (304/127) ![(1),(-64/127),(128/127),(-224/127)]
  have H:=mixedIntCert_to_rat roots 127 ![(127),(-127),(-127),(-127),(-127)] (304) ![(127),(-64),(128),(-224)] (by decide) i104
  have S:(fun j:Fin 5=>((![(127),(-127),(-127),(-127),(-127)]:Fin 5→ℤ) j:ℚ)/((127:ℤ):ℚ))=(![(1),(-1),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(127),(-64),(128),(-224)]:Fin 4→ℤ) j:ℚ)/((127:ℤ):ℚ))=(![(1),(-64/127),(128/127),(-224/127)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((304:ℤ):ℚ)/((127:ℤ):ℚ)=(304/127:ℚ):=by norm_num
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


theorem i106:mixedIntCert 3 roots 71 ![(71),(-71),(-71),(71),(-71)] (176) ![(71),(-48),(80),(-128)]:=by decide +kernel
theorem c106:rationalCert 3 roots (maskData 106) (newK 106) (newDual 106):=by
  change rationalCert 3 roots ![(1),(-1),(-1),(1),(-1)] (176/71) ![(1),(-48/71),(80/71),(-128/71)]
  have H:=mixedIntCert_to_rat roots 71 ![(71),(-71),(-71),(71),(-71)] (176) ![(71),(-48),(80),(-128)] (by decide) i106
  have S:(fun j:Fin 5=>((![(71),(-71),(-71),(71),(-71)]:Fin 5→ℤ) j:ℚ)/((71:ℤ):ℚ))=(![(1),(-1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(71),(-48),(80),(-128)]:Fin 4→ℤ) j:ℚ)/((71:ℤ):ℚ))=(![(1),(-48/71),(80/71),(-128/71)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((176:ℤ):ℚ)/((71:ℤ):ℚ)=(176/71:ℚ):=by norm_num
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
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S1
