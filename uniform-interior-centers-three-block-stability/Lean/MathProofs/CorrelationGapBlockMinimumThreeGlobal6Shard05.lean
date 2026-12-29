import MathProofs.CorrelationGapBlockMinimumThreeGlobal6Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S6
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i080:mixedIntCert 3 roots 7 ![(1),(-1),(1),(7),(-7)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c080:rationalCert 3 roots (maskData 80) (newK 80) (newDual 80):=by
  change rationalCert 3 roots ![(1/7),(-1/7),(1/7),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(1),(-1),(1),(7),(-7)] (0) ![(7),(0),(0),(0)] (by decide) i080
  have S:(fun j:Fin 5=>((![(1),(-1),(1),(7),(-7)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1/7),(-1/7),(1/7),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i081:mixedIntCert 3 roots 7 ![(1),(-1),(1),(7),(-1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c081:rationalCert 3 roots (maskData 81) (newK 81) (newDual 81):=by
  change rationalCert 3 roots ![(1/7),(-1/7),(1/7),(1),(-1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(1),(-1),(1),(7),(-1)] (0) ![(7),(0),(0),(0)] (by decide) i081
  have S:(fun j:Fin 5=>((![(1),(-1),(1),(7),(-1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1/7),(-1/7),(1/7),(1),(-1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i082:mixedIntCert 3 roots 7 ![(1),(-1),(1),(7),(1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c082:rationalCert 3 roots (maskData 82) (newK 82) (newDual 82):=by
  change rationalCert 3 roots ![(1/7),(-1/7),(1/7),(1),(1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(1),(-1),(1),(7),(1)] (0) ![(7),(0),(0),(0)] (by decide) i082
  have S:(fun j:Fin 5=>((![(1),(-1),(1),(7),(1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1/7),(-1/7),(1/7),(1),(1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i083:mixedIntCert 3 roots 7 ![(1),(-1),(1),(7),(7)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c083:rationalCert 3 roots (maskData 83) (newK 83) (newDual 83):=by
  change rationalCert 3 roots ![(1/7),(-1/7),(1/7),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(1),(-1),(1),(7),(7)] (0) ![(7),(0),(0),(0)] (by decide) i083
  have S:(fun j:Fin 5=>((![(1),(-1),(1),(7),(7)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1/7),(-1/7),(1/7),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i084:mixedIntCert 3 roots 5 ![(1),(1),(-1),(-5),(-5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c084:rationalCert 3 roots (maskData 84) (newK 84) (newDual 84):=by
  change rationalCert 3 roots ![(1/5),(1/5),(-1/5),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(1),(1),(-1),(-5),(-5)] (0) ![(5),(0),(0),(0)] (by decide) i084
  have S:(fun j:Fin 5=>((![(1),(1),(-1),(-5),(-5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1/5),(1/5),(-1/5),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i085:mixedIntCert 3 roots 5 ![(1),(1),(-1),(-5),(-1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c085:rationalCert 3 roots (maskData 85) (newK 85) (newDual 85):=by
  change rationalCert 3 roots ![(1/5),(1/5),(-1/5),(-1),(-1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(1),(1),(-1),(-5),(-1)] (0) ![(5),(0),(0),(0)] (by decide) i085
  have S:(fun j:Fin 5=>((![(1),(1),(-1),(-5),(-1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1/5),(1/5),(-1/5),(-1),(-1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i086:mixedIntCert 3 roots 5 ![(1),(1),(-1),(-5),(1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c086:rationalCert 3 roots (maskData 86) (newK 86) (newDual 86):=by
  change rationalCert 3 roots ![(1/5),(1/5),(-1/5),(-1),(1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(1),(1),(-1),(-5),(1)] (0) ![(5),(0),(0),(0)] (by decide) i086
  have S:(fun j:Fin 5=>((![(1),(1),(-1),(-5),(1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1/5),(1/5),(-1/5),(-1),(1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i087:mixedIntCert 3 roots 5 ![(1),(1),(-1),(-5),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c087:rationalCert 3 roots (maskData 87) (newK 87) (newDual 87):=by
  change rationalCert 3 roots ![(1/5),(1/5),(-1/5),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(1),(1),(-1),(-5),(5)] (0) ![(5),(0),(0),(0)] (by decide) i087
  have S:(fun j:Fin 5=>((![(1),(1),(-1),(-5),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1/5),(1/5),(-1/5),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i088:mixedIntCert 3 roots 3392 ![(1696),(-1696),(-3392),(-3392),(-3392)] (-4366) ![(9386),(-8991),(2997),(4144)]:=by decide +kernel
theorem c088:rationalCert 3 roots (maskData 88) (newK 88) (newDual 88):=by
  change rationalCert 3 roots ![(1/2),(-1/2),(-1),(-1),(-1)] (-2183/1696) ![(4693/1696),(-8991/3392),(2997/3392),(259/212)]
  have H:=mixedIntCert_to_rat roots 3392 ![(1696),(-1696),(-3392),(-3392),(-3392)] (-4366) ![(9386),(-8991),(2997),(4144)] (by decide) i088
  have S:(fun j:Fin 5=>((![(1696),(-1696),(-3392),(-3392),(-3392)]:Fin 5→ℤ) j:ℚ)/((3392:ℤ):ℚ))=(![(1/2),(-1/2),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(9386),(-8991),(2997),(4144)]:Fin 4→ℤ) j:ℚ)/((3392:ℤ):ℚ))=(![(4693/1696),(-8991/3392),(2997/3392),(259/212)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-4366:ℤ):ℚ)/((3392:ℤ):ℚ)=(-2183/1696:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i089:mixedIntCert 3 roots 3392 ![(1696),(-1696),(-3392),(-3392),(-1696)] (-2242) ![(6470),(-4617),(1539),(2128)]:=by decide +kernel
theorem c089:rationalCert 3 roots (maskData 89) (newK 89) (newDual 89):=by
  change rationalCert 3 roots ![(1/2),(-1/2),(-1),(-1),(-1/2)] (-1121/1696) ![(3235/1696),(-4617/3392),(1539/3392),(133/212)]
  have H:=mixedIntCert_to_rat roots 3392 ![(1696),(-1696),(-3392),(-3392),(-1696)] (-2242) ![(6470),(-4617),(1539),(2128)] (by decide) i089
  have S:(fun j:Fin 5=>((![(1696),(-1696),(-3392),(-3392),(-1696)]:Fin 5→ℤ) j:ℚ)/((3392:ℤ):ℚ))=(![(1/2),(-1/2),(-1),(-1),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(6470),(-4617),(1539),(2128)]:Fin 4→ℤ) j:ℚ)/((3392:ℤ):ℚ))=(![(3235/1696),(-4617/3392),(1539/3392),(133/212)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-2242:ℤ):ℚ)/((3392:ℤ):ℚ)=(-1121/1696:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i090:mixedIntCert 3 roots 2 ![(1),(-1),(-2),(-2),(1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c090:rationalCert 3 roots (maskData 90) (newK 90) (newDual 90):=by
  change rationalCert 3 roots ![(1/2),(-1/2),(-1),(-1),(1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(1),(-1),(-2),(-2),(1)] (0) ![(2),(0),(0),(0)] (by decide) i090
  have S:(fun j:Fin 5=>((![(1),(-1),(-2),(-2),(1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1/2),(-1/2),(-1),(-1),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i091:mixedIntCert 3 roots 2 ![(1),(-1),(-2),(-2),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c091:rationalCert 3 roots (maskData 91) (newK 91) (newDual 91):=by
  change rationalCert 3 roots ![(1/2),(-1/2),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(1),(-1),(-2),(-2),(2)] (0) ![(2),(0),(0),(0)] (by decide) i091
  have S:(fun j:Fin 5=>((![(1),(-1),(-2),(-2),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1/2),(-1/2),(-1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i092:mixedIntCert 3 roots 2 ![(1),(2),(1),(-2),(-2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c092:rationalCert 3 roots (maskData 92) (newK 92) (newDual 92):=by
  change rationalCert 3 roots ![(1/2),(1),(1/2),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(1),(2),(1),(-2),(-2)] (0) ![(2),(0),(0),(0)] (by decide) i092
  have S:(fun j:Fin 5=>((![(1),(2),(1),(-2),(-2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1/2),(1),(1/2),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i093:mixedIntCert 3 roots 2 ![(1),(2),(1),(-2),(-1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c093:rationalCert 3 roots (maskData 93) (newK 93) (newDual 93):=by
  change rationalCert 3 roots ![(1/2),(1),(1/2),(-1),(-1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(1),(2),(1),(-2),(-1)] (0) ![(2),(0),(0),(0)] (by decide) i093
  have S:(fun j:Fin 5=>((![(1),(2),(1),(-2),(-1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1/2),(1),(1/2),(-1),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i094:mixedIntCert 3 roots 2 ![(1),(2),(1),(-2),(1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c094:rationalCert 3 roots (maskData 94) (newK 94) (newDual 94):=by
  change rationalCert 3 roots ![(1/2),(1),(1/2),(-1),(1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(1),(2),(1),(-2),(1)] (0) ![(2),(0),(0),(0)] (by decide) i094
  have S:(fun j:Fin 5=>((![(1),(2),(1),(-2),(1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1/2),(1),(1/2),(-1),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i095:mixedIntCert 3 roots 2 ![(1),(2),(1),(-2),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c095:rationalCert 3 roots (maskData 95) (newK 95) (newDual 95):=by
  change rationalCert 3 roots ![(1/2),(1),(1/2),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(1),(2),(1),(-2),(2)] (0) ![(2),(0),(0),(0)] (by decide) i095
  have S:(fun j:Fin 5=>((![(1),(2),(1),(-2),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1/2),(1),(1/2),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S6
