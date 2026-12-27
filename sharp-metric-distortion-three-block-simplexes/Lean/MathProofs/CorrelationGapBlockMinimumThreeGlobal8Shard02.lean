import MathProofs.CorrelationGapBlockMinimumThreeGlobal8Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i032:mixedIntCert 3 roots 3 ![(-3),(1),(3),(3),(-1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c032:rationalCert 3 roots (maskData 32) (newK 32) (newDual 32):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(-1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(1),(3),(3),(-1)] (0) ![(3),(0),(0),(0)] (by decide) i032
  have S:(fun j:Fin 5=>((![(-3),(1),(3),(3),(-1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(1/3),(1),(1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i033:mixedIntCert 3 roots 3 ![(-3),(1),(3),(3),(1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c033:rationalCert 3 roots (maskData 33) (newK 33) (newDual 33):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(1),(3),(3),(1)] (0) ![(3),(0),(0),(0)] (by decide) i033
  have S:(fun j:Fin 5=>((![(-3),(1),(3),(3),(1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(1/3),(1),(1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i034:mixedIntCert 3 roots 3 ![(-3),(1),(3),(3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c034:rationalCert 3 roots (maskData 34) (newK 34) (newDual 34):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(1),(3),(3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i034
  have S:(fun j:Fin 5=>((![(-3),(1),(3),(3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(1/3),(1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i035:mixedIntCert 3 roots 2 ![(-2),(1),(2),(1),(-2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c035:rationalCert 3 roots (maskData 35) (newK 35) (newDual 35):=by
  change rationalCert 3 roots ![(-1),(1/2),(1),(1/2),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-2),(1),(2),(1),(-2)] (0) ![(2),(0),(0),(0)] (by decide) i035
  have S:(fun j:Fin 5=>((![(-2),(1),(2),(1),(-2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1),(1/2),(1),(1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i036:mixedIntCert 3 roots 2 ![(-2),(1),(2),(1),(-1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c036:rationalCert 3 roots (maskData 36) (newK 36) (newDual 36):=by
  change rationalCert 3 roots ![(-1),(1/2),(1),(1/2),(-1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-2),(1),(2),(1),(-1)] (0) ![(2),(0),(0),(0)] (by decide) i036
  have S:(fun j:Fin 5=>((![(-2),(1),(2),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1),(1/2),(1),(1/2),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i037:mixedIntCert 3 roots 2 ![(-2),(1),(2),(1),(1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c037:rationalCert 3 roots (maskData 37) (newK 37) (newDual 37):=by
  change rationalCert 3 roots ![(-1),(1/2),(1),(1/2),(1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-2),(1),(2),(1),(1)] (0) ![(2),(0),(0),(0)] (by decide) i037
  have S:(fun j:Fin 5=>((![(-2),(1),(2),(1),(1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1),(1/2),(1),(1/2),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i038:mixedIntCert 3 roots 2 ![(-2),(1),(2),(1),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c038:rationalCert 3 roots (maskData 38) (newK 38) (newDual 38):=by
  change rationalCert 3 roots ![(-1),(1/2),(1),(1/2),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-2),(1),(2),(1),(2)] (0) ![(2),(0),(0),(0)] (by decide) i038
  have S:(fun j:Fin 5=>((![(-2),(1),(2),(1),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1),(1/2),(1),(1/2),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i039:mixedIntCert 3 roots 1 ![(-1),(1),(-1),(-1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c039:rationalCert 3 roots (maskData 39) (newK 39) (newDual 39):=by
  change rationalCert 3 roots ![(-1),(1),(-1),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(1),(-1),(-1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i039
  have S:(fun j:Fin 5=>((![(-1),(1),(-1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(1),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i040:mixedIntCert 3 roots 1 ![(-1),(1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c040:rationalCert 3 roots (maskData 40) (newK 40) (newDual 40):=by
  change rationalCert 3 roots ![(-1),(1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(1),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i040
  have S:(fun j:Fin 5=>((![(-1),(1),(-1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(1),(-1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i041:mixedIntCert 3 roots 1 ![(-1),(1),(-1),(1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c041:rationalCert 3 roots (maskData 41) (newK 41) (newDual 41):=by
  change rationalCert 3 roots ![(-1),(1),(-1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(1),(-1),(1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i041
  have S:(fun j:Fin 5=>((![(-1),(1),(-1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i042:mixedIntCert 3 roots 1 ![(-1),(1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c042:rationalCert 3 roots (maskData 42) (newK 42) (newDual 42):=by
  change rationalCert 3 roots ![(-1),(1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i042
  have S:(fun j:Fin 5=>((![(-1),(1),(-1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(1),(-1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i043:mixedIntCert 3 roots 1 ![(-1),(1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c043:rationalCert 3 roots (maskData 43) (newK 43) (newDual 43):=by
  change rationalCert 3 roots ![(-1),(1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i043
  have S:(fun j:Fin 5=>((![(-1),(1),(1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(1),(1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i044:mixedIntCert 3 roots 1 ![(-1),(1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c044:rationalCert 3 roots (maskData 44) (newK 44) (newDual 44):=by
  change rationalCert 3 roots ![(-1),(1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i044
  have S:(fun j:Fin 5=>((![(-1),(1),(1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(1),(1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i045:mixedIntCert 3 roots 1 ![(-1),(1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c045:rationalCert 3 roots (maskData 45) (newK 45) (newDual 45):=by
  change rationalCert 3 roots ![(-1),(1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i045
  have S:(fun j:Fin 5=>((![(-1),(1),(1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(1),(1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i046:mixedIntCert 3 roots 1 ![(-1),(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c046:rationalCert 3 roots (maskData 46) (newK 46) (newDual 46):=by
  change rationalCert 3 roots ![(-1),(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i046
  have S:(fun j:Fin 5=>((![(-1),(1),(1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(1),(1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i047:mixedIntCert 3 roots 6485 ![(-3891),(-6485),(-3891),(3891),(-6485)] (-9204) ![(19121),(-18954),(6318),(8736)]:=by decide +kernel
theorem c047:rationalCert 3 roots (maskData 47) (newK 47) (newDual 47):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(-1)] (-9204/6485) ![(19121/6485),(-18954/6485),(6318/6485),(8736/6485)]
  have H:=mixedIntCert_to_rat roots 6485 ![(-3891),(-6485),(-3891),(3891),(-6485)] (-9204) ![(19121),(-18954),(6318),(8736)] (by decide) i047
  have S:(fun j:Fin 5=>((![(-3891),(-6485),(-3891),(3891),(-6485)]:Fin 5→ℤ) j:ℚ)/((6485:ℤ):ℚ))=(![(-3/5),(-1),(-3/5),(3/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(19121),(-18954),(6318),(8736)]:Fin 4→ℤ) j:ℚ)/((6485:ℤ):ℚ))=(![(19121/6485),(-18954/6485),(6318/6485),(8736/6485)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-9204:ℤ):ℚ)/((6485:ℤ):ℚ)=(-9204/6485:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
