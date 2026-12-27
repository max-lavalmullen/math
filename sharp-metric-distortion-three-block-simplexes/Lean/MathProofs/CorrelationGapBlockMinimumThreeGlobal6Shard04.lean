import MathProofs.CorrelationGapBlockMinimumThreeGlobal6Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S6
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i064:mixedIntCert 3 roots 5 ![(-1),(-1),(1),(5),(-1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c064:rationalCert 3 roots (maskData 64) (newK 64) (newDual 64):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(-1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-1),(-1),(1),(5),(-1)] (0) ![(5),(0),(0),(0)] (by decide) i064
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(5),(-1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1/5),(-1/5),(1/5),(1),(-1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i065:mixedIntCert 3 roots 5 ![(-1),(-1),(1),(5),(1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c065:rationalCert 3 roots (maskData 65) (newK 65) (newDual 65):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-1),(-1),(1),(5),(1)] (0) ![(5),(0),(0),(0)] (by decide) i065
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(5),(1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1/5),(-1/5),(1/5),(1),(1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i066:mixedIntCert 3 roots 5 ![(-1),(-1),(1),(5),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c066:rationalCert 3 roots (maskData 66) (newK 66) (newDual 66):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-1),(-1),(1),(5),(5)] (0) ![(5),(0),(0),(0)] (by decide) i066
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(5),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1/5),(-1/5),(1/5),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i067:mixedIntCert 3 roots 1484 ![(-212),(212),(-212),(-1484),(-1484)] (-118) ![(1646),(-243),(81),(112)]:=by decide +kernel
theorem c067:rationalCert 3 roots (maskData 67) (newK 67) (newDual 67):=by
  change rationalCert 3 roots ![(-1/7),(1/7),(-1/7),(-1),(-1)] (-59/742) ![(823/742),(-243/1484),(81/1484),(4/53)]
  have H:=mixedIntCert_to_rat roots 1484 ![(-212),(212),(-212),(-1484),(-1484)] (-118) ![(1646),(-243),(81),(112)] (by decide) i067
  have S:(fun j:Fin 5=>((![(-212),(212),(-212),(-1484),(-1484)]:Fin 5→ℤ) j:ℚ)/((1484:ℤ):ℚ))=(![(-1/7),(1/7),(-1/7),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1646),(-243),(81),(112)]:Fin 4→ℤ) j:ℚ)/((1484:ℤ):ℚ))=(![(823/742),(-243/1484),(81/1484),(4/53)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-118:ℤ):ℚ)/((1484:ℤ):ℚ)=(-59/742:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i068:mixedIntCert 3 roots 7 ![(-1),(1),(-1),(-7),(-1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c068:rationalCert 3 roots (maskData 68) (newK 68) (newDual 68):=by
  change rationalCert 3 roots ![(-1/7),(1/7),(-1/7),(-1),(-1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(-1),(1),(-1),(-7),(-1)] (0) ![(7),(0),(0),(0)] (by decide) i068
  have S:(fun j:Fin 5=>((![(-1),(1),(-1),(-7),(-1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(-1/7),(1/7),(-1/7),(-1),(-1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i069:mixedIntCert 3 roots 7 ![(-1),(1),(-1),(-7),(1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c069:rationalCert 3 roots (maskData 69) (newK 69) (newDual 69):=by
  change rationalCert 3 roots ![(-1/7),(1/7),(-1/7),(-1),(1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(-1),(1),(-1),(-7),(1)] (0) ![(7),(0),(0),(0)] (by decide) i069
  have S:(fun j:Fin 5=>((![(-1),(1),(-1),(-7),(1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(-1/7),(1/7),(-1/7),(-1),(1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i070:mixedIntCert 3 roots 7 ![(-1),(1),(-1),(-7),(7)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c070:rationalCert 3 roots (maskData 70) (newK 70) (newDual 70):=by
  change rationalCert 3 roots ![(-1/7),(1/7),(-1/7),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(-1),(1),(-1),(-7),(7)] (0) ![(7),(0),(0),(0)] (by decide) i070
  have S:(fun j:Fin 5=>((![(-1),(1),(-1),(-7),(7)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(-1/7),(1/7),(-1/7),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i071:mixedIntCert 3 roots 1696 ![(0),(-1696),(-1696),(0),(-1696)] (-2714) ![(5422),(-5589),(1863),(2576)]:=by decide +kernel
theorem c071:rationalCert 3 roots (maskData 71) (newK 71) (newDual 71):=by
  change rationalCert 3 roots ![(0),(-1),(-1),(0),(-1)] (-1357/848) ![(2711/848),(-5589/1696),(1863/1696),(161/106)]
  have H:=mixedIntCert_to_rat roots 1696 ![(0),(-1696),(-1696),(0),(-1696)] (-2714) ![(5422),(-5589),(1863),(2576)] (by decide) i071
  have S:(fun j:Fin 5=>((![(0),(-1696),(-1696),(0),(-1696)]:Fin 5→ℤ) j:ℚ)/((1696:ℤ):ℚ))=(![(0),(-1),(-1),(0),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5422),(-5589),(1863),(2576)]:Fin 4→ℤ) j:ℚ)/((1696:ℤ):ℚ))=(![(2711/848),(-5589/1696),(1863/1696),(161/106)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-2714:ℤ):ℚ)/((1696:ℤ):ℚ)=(-1357/848:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i072:mixedIntCert 3 roots 1696 ![(0),(-1696),(-1696),(0),(0)] (-590) ![(2506),(-1215),(405),(560)]:=by decide +kernel
theorem c072:rationalCert 3 roots (maskData 72) (newK 72) (newDual 72):=by
  change rationalCert 3 roots ![(0),(-1),(-1),(0),(0)] (-295/848) ![(1253/848),(-1215/1696),(405/1696),(35/106)]
  have H:=mixedIntCert_to_rat roots 1696 ![(0),(-1696),(-1696),(0),(0)] (-590) ![(2506),(-1215),(405),(560)] (by decide) i072
  have S:(fun j:Fin 5=>((![(0),(-1696),(-1696),(0),(0)]:Fin 5→ℤ) j:ℚ)/((1696:ℤ):ℚ))=(![(0),(-1),(-1),(0),(0)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2506),(-1215),(405),(560)]:Fin 4→ℤ) j:ℚ)/((1696:ℤ):ℚ))=(![(1253/848),(-1215/1696),(405/1696),(35/106)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-590:ℤ):ℚ)/((1696:ℤ):ℚ)=(-295/848:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i073:mixedIntCert 3 roots 1 ![(0),(-1),(-1),(0),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c073:rationalCert 3 roots (maskData 73) (newK 73) (newDual 73):=by
  change rationalCert 3 roots ![(0),(-1),(-1),(0),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(0),(-1),(-1),(0),(1)] (0) ![(1),(0),(0),(0)] (by decide) i073
  have S:(fun j:Fin 5=>((![(0),(-1),(-1),(0),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(0),(-1),(-1),(0),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i074:mixedIntCert 3 roots 1 ![(0),(0),(0),(0),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c074:rationalCert 3 roots (maskData 74) (newK 74) (newDual 74):=by
  change rationalCert 3 roots ![(0),(0),(0),(0),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(0),(0),(0),(0),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i074
  have S:(fun j:Fin 5=>((![(0),(0),(0),(0),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(0),(0),(0),(0),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i075:mixedIntCert 3 roots 1 ![(0),(0),(0),(0),(0)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c075:rationalCert 3 roots (maskData 75) (newK 75) (newDual 75):=by
  change rationalCert 3 roots ![(0),(0),(0),(0),(0)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(0),(0),(0),(0),(0)] (0) ![(1),(0),(0),(0)] (by decide) i075
  have S:(fun j:Fin 5=>((![(0),(0),(0),(0),(0)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(0),(0),(0),(0),(0)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i076:mixedIntCert 3 roots 1 ![(0),(0),(0),(0),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c076:rationalCert 3 roots (maskData 76) (newK 76) (newDual 76):=by
  change rationalCert 3 roots ![(0),(0),(0),(0),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(0),(0),(0),(0),(1)] (0) ![(1),(0),(0),(0)] (by decide) i076
  have S:(fun j:Fin 5=>((![(0),(0),(0),(0),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(0),(0),(0),(0),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i077:mixedIntCert 3 roots 1 ![(0),(1),(1),(0),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c077:rationalCert 3 roots (maskData 77) (newK 77) (newDual 77):=by
  change rationalCert 3 roots ![(0),(1),(1),(0),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(0),(1),(1),(0),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i077
  have S:(fun j:Fin 5=>((![(0),(1),(1),(0),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(0),(1),(1),(0),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i078:mixedIntCert 3 roots 1 ![(0),(1),(1),(0),(0)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c078:rationalCert 3 roots (maskData 78) (newK 78) (newDual 78):=by
  change rationalCert 3 roots ![(0),(1),(1),(0),(0)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(0),(1),(1),(0),(0)] (0) ![(1),(0),(0),(0)] (by decide) i078
  have S:(fun j:Fin 5=>((![(0),(1),(1),(0),(0)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(0),(1),(1),(0),(0)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i079:mixedIntCert 3 roots 1 ![(0),(1),(1),(0),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c079:rationalCert 3 roots (maskData 79) (newK 79) (newDual 79):=by
  change rationalCert 3 roots ![(0),(1),(1),(0),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(0),(1),(1),(0),(1)] (0) ![(1),(0),(0),(0)] (by decide) i079
  have S:(fun j:Fin 5=>((![(0),(1),(1),(0),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(0),(1),(1),(0),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S6
