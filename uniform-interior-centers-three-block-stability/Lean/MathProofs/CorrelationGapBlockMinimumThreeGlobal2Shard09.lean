import MathProofs.CorrelationGapBlockMinimumThreeGlobal2Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i144:mixedIntCert 3 roots 2 ![(2),(2),(1),(-1),(-1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c144:rationalCert 3 roots (maskData 144) (newK 144) (newDual 144):=by
  change rationalCert 3 roots ![(1),(1),(1/2),(-1/2),(-1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(2),(2),(1),(-1),(-1)] (0) ![(2),(0),(0),(0)] (by decide) i144
  have S:(fun j:Fin 5=>((![(2),(2),(1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(1),(1/2),(-1/2),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i145:mixedIntCert 3 roots 2 ![(2),(2),(1),(-1),(1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c145:rationalCert 3 roots (maskData 145) (newK 145) (newDual 145):=by
  change rationalCert 3 roots ![(1),(1),(1/2),(-1/2),(1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(2),(2),(1),(-1),(1)] (0) ![(2),(0),(0),(0)] (by decide) i145
  have S:(fun j:Fin 5=>((![(2),(2),(1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(1),(1/2),(-1/2),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i146:mixedIntCert 3 roots 2 ![(2),(2),(1),(-1),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c146:rationalCert 3 roots (maskData 146) (newK 146) (newDual 146):=by
  change rationalCert 3 roots ![(1),(1),(1/2),(-1/2),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(2),(2),(1),(-1),(2)] (0) ![(2),(0),(0),(0)] (by decide) i146
  have S:(fun j:Fin 5=>((![(2),(2),(1),(-1),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(1),(1/2),(-1/2),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i147:mixedIntCert 3 roots 1 ![(1),(1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c147:rationalCert 3 roots (maskData 147) (newK 147) (newDual 147):=by
  change rationalCert 3 roots ![(1),(1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i147
  have S:(fun j:Fin 5=>((![(1),(1),(1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(1),(1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i148:mixedIntCert 3 roots 1 ![(1),(1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c148:rationalCert 3 roots (maskData 148) (newK 148) (newDual 148):=by
  change rationalCert 3 roots ![(1),(1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i148
  have S:(fun j:Fin 5=>((![(1),(1),(1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(1),(1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i149:mixedIntCert 3 roots 1 ![(1),(1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c149:rationalCert 3 roots (maskData 149) (newK 149) (newDual 149):=by
  change rationalCert 3 roots ![(1),(1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i149
  have S:(fun j:Fin 5=>((![(1),(1),(1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(1),(1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i150:mixedIntCert 3 roots 1 ![(1),(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c150:rationalCert 3 roots (maskData 150) (newK 150) (newDual 150):=by
  change rationalCert 3 roots ![(1),(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i150
  have S:(fun j:Fin 5=>((![(1),(1),(1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(1),(1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
