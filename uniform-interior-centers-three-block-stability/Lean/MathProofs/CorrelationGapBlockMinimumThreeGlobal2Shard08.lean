import MathProofs.CorrelationGapBlockMinimumThreeGlobal2Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i128:mixedIntCert 3 roots 5 ![(5),(1),(-1),(-1),(-1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c128:rationalCert 3 roots (maskData 128) (newK 128) (newDual 128):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(-1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(5),(1),(-1),(-1),(-1)] (0) ![(5),(0),(0),(0)] (by decide) i128
  have S:(fun j:Fin 5=>((![(5),(1),(-1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(1/5),(-1/5),(-1/5),(-1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i129:mixedIntCert 3 roots 5 ![(5),(1),(-1),(-1),(1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c129:rationalCert 3 roots (maskData 129) (newK 129) (newDual 129):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(5),(1),(-1),(-1),(1)] (0) ![(5),(0),(0),(0)] (by decide) i129
  have S:(fun j:Fin 5=>((![(5),(1),(-1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(1/5),(-1/5),(-1/5),(1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i130:mixedIntCert 3 roots 5 ![(5),(1),(-1),(-1),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c130:rationalCert 3 roots (maskData 130) (newK 130) (newDual 130):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(5),(1),(-1),(-1),(5)] (0) ![(5),(0),(0),(0)] (by decide) i130
  have S:(fun j:Fin 5=>((![(5),(1),(-1),(-1),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(1/5),(-1/5),(-1/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i131:mixedIntCert 3 roots 381 ![(381),(127),(-127),(-381),(-381)] (456) ![(381),(-96),(192),(-336)]:=by decide +kernel
theorem c131:rationalCert 3 roots (maskData 131) (newK 131) (newDual 131):=by
  change rationalCert 3 roots ![(1),(1/3),(-1/3),(-1),(-1)] (152/127) ![(1),(-32/127),(64/127),(-112/127)]
  have H:=mixedIntCert_to_rat roots 381 ![(381),(127),(-127),(-381),(-381)] (456) ![(381),(-96),(192),(-336)] (by decide) i131
  have S:(fun j:Fin 5=>((![(381),(127),(-127),(-381),(-381)]:Fin 5→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(1/3),(-1/3),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(381),(-96),(192),(-336)]:Fin 4→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(-32/127),(64/127),(-112/127)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((456:ℤ):ℚ)/((381:ℤ):ℚ)=(152/127:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i132:mixedIntCert 3 roots 381 ![(381),(127),(-127),(-381),(-127)] (152) ![(381),(-32),(64),(-112)]:=by decide +kernel
theorem c132:rationalCert 3 roots (maskData 132) (newK 132) (newDual 132):=by
  change rationalCert 3 roots ![(1),(1/3),(-1/3),(-1),(-1/3)] (152/381) ![(1),(-32/381),(64/381),(-112/381)]
  have H:=mixedIntCert_to_rat roots 381 ![(381),(127),(-127),(-381),(-127)] (152) ![(381),(-32),(64),(-112)] (by decide) i132
  have S:(fun j:Fin 5=>((![(381),(127),(-127),(-381),(-127)]:Fin 5→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(1/3),(-1/3),(-1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(381),(-32),(64),(-112)]:Fin 4→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(-32/381),(64/381),(-112/381)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((152:ℤ):ℚ)/((381:ℤ):ℚ)=(152/381:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i133:mixedIntCert 3 roots 3 ![(3),(1),(-1),(-3),(1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c133:rationalCert 3 roots (maskData 133) (newK 133) (newDual 133):=by
  change rationalCert 3 roots ![(1),(1/3),(-1/3),(-1),(1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(1),(-1),(-3),(1)] (0) ![(3),(0),(0),(0)] (by decide) i133
  have S:(fun j:Fin 5=>((![(3),(1),(-1),(-3),(1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(1/3),(-1/3),(-1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i134:mixedIntCert 3 roots 3 ![(3),(1),(-1),(-3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c134:rationalCert 3 roots (maskData 134) (newK 134) (newDual 134):=by
  change rationalCert 3 roots ![(1),(1/3),(-1/3),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(1),(-1),(-3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i134
  have S:(fun j:Fin 5=>((![(3),(1),(-1),(-3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(1/3),(-1/3),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i135:mixedIntCert 3 roots 1 ![(1),(1),(-1),(-1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c135:rationalCert 3 roots (maskData 135) (newK 135) (newDual 135):=by
  change rationalCert 3 roots ![(1),(1),(-1),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(1),(-1),(-1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i135
  have S:(fun j:Fin 5=>((![(1),(1),(-1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(1),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i136:mixedIntCert 3 roots 1 ![(1),(1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c136:rationalCert 3 roots (maskData 136) (newK 136) (newDual 136):=by
  change rationalCert 3 roots ![(1),(1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i136
  have S:(fun j:Fin 5=>((![(1),(1),(-1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(1),(-1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i137:mixedIntCert 3 roots 1 ![(1),(1),(-1),(1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c137:rationalCert 3 roots (maskData 137) (newK 137) (newDual 137):=by
  change rationalCert 3 roots ![(1),(1),(-1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(1),(-1),(1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i137
  have S:(fun j:Fin 5=>((![(1),(1),(-1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i138:mixedIntCert 3 roots 1 ![(1),(1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c138:rationalCert 3 roots (maskData 138) (newK 138) (newDual 138):=by
  change rationalCert 3 roots ![(1),(1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i138
  have S:(fun j:Fin 5=>((![(1),(1),(-1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(1),(-1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i139:mixedIntCert 3 roots 3 ![(3),(3),(1),(-3),(-3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c139:rationalCert 3 roots (maskData 139) (newK 139) (newDual 139):=by
  change rationalCert 3 roots ![(1),(1),(1/3),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(3),(1),(-3),(-3)] (0) ![(3),(0),(0),(0)] (by decide) i139
  have S:(fun j:Fin 5=>((![(3),(3),(1),(-3),(-3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(1),(1/3),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i140:mixedIntCert 3 roots 3 ![(3),(3),(1),(-3),(-1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c140:rationalCert 3 roots (maskData 140) (newK 140) (newDual 140):=by
  change rationalCert 3 roots ![(1),(1),(1/3),(-1),(-1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(3),(1),(-3),(-1)] (0) ![(3),(0),(0),(0)] (by decide) i140
  have S:(fun j:Fin 5=>((![(3),(3),(1),(-3),(-1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(1),(1/3),(-1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i141:mixedIntCert 3 roots 3 ![(3),(3),(1),(-3),(1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c141:rationalCert 3 roots (maskData 141) (newK 141) (newDual 141):=by
  change rationalCert 3 roots ![(1),(1),(1/3),(-1),(1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(3),(1),(-3),(1)] (0) ![(3),(0),(0),(0)] (by decide) i141
  have S:(fun j:Fin 5=>((![(3),(3),(1),(-3),(1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(1),(1/3),(-1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i142:mixedIntCert 3 roots 3 ![(3),(3),(1),(-3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c142:rationalCert 3 roots (maskData 142) (newK 142) (newDual 142):=by
  change rationalCert 3 roots ![(1),(1),(1/3),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(3),(1),(-3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i142
  have S:(fun j:Fin 5=>((![(3),(3),(1),(-3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(1),(1/3),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i143:mixedIntCert 3 roots 2 ![(2),(2),(1),(-1),(-2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c143:rationalCert 3 roots (maskData 143) (newK 143) (newDual 143):=by
  change rationalCert 3 roots ![(1),(1),(1/2),(-1/2),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(2),(2),(1),(-1),(-2)] (0) ![(2),(0),(0),(0)] (by decide) i143
  have S:(fun j:Fin 5=>((![(2),(2),(1),(-1),(-2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(1),(1/2),(-1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
