import MathProofs.CorrelationGapBlockMinimumThreeGlobal6Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S6
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i048:mixedIntCert 3 roots 2120 ![(-1272),(-2120),(-1272),(1272),(-1272)] (-1534) ![(4226),(-3159),(1053),(1456)]:=by decide +kernel
theorem c048:rationalCert 3 roots (maskData 48) (newK 48) (newDual 48):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(-3/5)] (-767/1060) ![(2113/1060),(-3159/2120),(1053/2120),(182/265)]
  have H:=mixedIntCert_to_rat roots 2120 ![(-1272),(-2120),(-1272),(1272),(-1272)] (-1534) ![(4226),(-3159),(1053),(1456)] (by decide) i048
  have S:(fun j:Fin 5=>((![(-1272),(-2120),(-1272),(1272),(-1272)]:Fin 5→ℤ) j:ℚ)/((2120:ℤ):ℚ))=(![(-3/5),(-1),(-3/5),(3/5),(-3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(4226),(-3159),(1053),(1456)]:Fin 4→ℤ) j:ℚ)/((2120:ℤ):ℚ))=(![(2113/1060),(-3159/2120),(1053/2120),(182/265)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-1534:ℤ):ℚ)/((2120:ℤ):ℚ)=(-767/1060:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i049:mixedIntCert 3 roots 5 ![(-3),(-5),(-3),(3),(3)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c049:rationalCert 3 roots (maskData 49) (newK 49) (newDual 49):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(3/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-3),(-5),(-3),(3),(3)] (0) ![(5),(0),(0),(0)] (by decide) i049
  have S:(fun j:Fin 5=>((![(-3),(-5),(-3),(3),(3)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-3/5),(-1),(-3/5),(3/5),(3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i050:mixedIntCert 3 roots 5 ![(-3),(-5),(-3),(3),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c050:rationalCert 3 roots (maskData 50) (newK 50) (newDual 50):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-3),(-5),(-3),(3),(5)] (0) ![(5),(0),(0),(0)] (by decide) i050
  have S:(fun j:Fin 5=>((![(-3),(-5),(-3),(3),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-3/5),(-1),(-3/5),(3/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i051:mixedIntCert 3 roots 5 ![(-3),(3),(5),(3),(-5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c051:rationalCert 3 roots (maskData 51) (newK 51) (newDual 51):=by
  change rationalCert 3 roots ![(-3/5),(3/5),(1),(3/5),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-3),(3),(5),(3),(-5)] (0) ![(5),(0),(0),(0)] (by decide) i051
  have S:(fun j:Fin 5=>((![(-3),(3),(5),(3),(-5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-3/5),(3/5),(1),(3/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i052:mixedIntCert 3 roots 5 ![(-3),(3),(5),(3),(-3)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c052:rationalCert 3 roots (maskData 52) (newK 52) (newDual 52):=by
  change rationalCert 3 roots ![(-3/5),(3/5),(1),(3/5),(-3/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-3),(3),(5),(3),(-3)] (0) ![(5),(0),(0),(0)] (by decide) i052
  have S:(fun j:Fin 5=>((![(-3),(3),(5),(3),(-3)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-3/5),(3/5),(1),(3/5),(-3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i053:mixedIntCert 3 roots 5 ![(-3),(3),(5),(3),(3)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c053:rationalCert 3 roots (maskData 53) (newK 53) (newDual 53):=by
  change rationalCert 3 roots ![(-3/5),(3/5),(1),(3/5),(3/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-3),(3),(5),(3),(3)] (0) ![(5),(0),(0),(0)] (by decide) i053
  have S:(fun j:Fin 5=>((![(-3),(3),(5),(3),(3)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-3/5),(3/5),(1),(3/5),(3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i054:mixedIntCert 3 roots 5 ![(-3),(3),(5),(3),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c054:rationalCert 3 roots (maskData 54) (newK 54) (newDual 54):=by
  change rationalCert 3 roots ![(-3/5),(3/5),(1),(3/5),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-3),(3),(5),(3),(5)] (0) ![(5),(0),(0),(0)] (by decide) i054
  have S:(fun j:Fin 5=>((![(-3),(3),(5),(3),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-3/5),(3/5),(1),(3/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i055:mixedIntCert 3 roots 848 ![(-424),(-848),(-424),(848),(-848)] (-826) ![(1982),(-1701),(567),(784)]:=by decide +kernel
theorem c055:rationalCert 3 roots (maskData 55) (newK 55) (newDual 55):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(-1)] (-413/424) ![(991/424),(-1701/848),(567/848),(49/53)]
  have H:=mixedIntCert_to_rat roots 848 ![(-424),(-848),(-424),(848),(-848)] (-826) ![(1982),(-1701),(567),(784)] (by decide) i055
  have S:(fun j:Fin 5=>((![(-424),(-848),(-424),(848),(-848)]:Fin 5→ℤ) j:ℚ)/((848:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1982),(-1701),(567),(784)]:Fin 4→ℤ) j:ℚ)/((848:ℤ):ℚ))=(![(991/424),(-1701/848),(567/848),(49/53)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-826:ℤ):ℚ)/((848:ℤ):ℚ)=(-413/424:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i056:mixedIntCert 3 roots 1696 ![(-848),(-1696),(-848),(1696),(-848)] (-590) ![(2506),(-1215),(405),(560)]:=by decide +kernel
theorem c056:rationalCert 3 roots (maskData 56) (newK 56) (newDual 56):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(-1/2)] (-295/848) ![(1253/848),(-1215/1696),(405/1696),(35/106)]
  have H:=mixedIntCert_to_rat roots 1696 ![(-848),(-1696),(-848),(1696),(-848)] (-590) ![(2506),(-1215),(405),(560)] (by decide) i056
  have S:(fun j:Fin 5=>((![(-848),(-1696),(-848),(1696),(-848)]:Fin 5→ℤ) j:ℚ)/((1696:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2506),(-1215),(405),(560)]:Fin 4→ℤ) j:ℚ)/((1696:ℤ):ℚ))=(![(1253/848),(-1215/1696),(405/1696),(35/106)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((-590:ℤ):ℚ)/((1696:ℤ):ℚ)=(-295/848:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i057:mixedIntCert 3 roots 2 ![(-1),(-2),(-1),(2),(1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c057:rationalCert 3 roots (maskData 57) (newK 57) (newDual 57):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-1),(-2),(-1),(2),(1)] (0) ![(2),(0),(0),(0)] (by decide) i057
  have S:(fun j:Fin 5=>((![(-1),(-2),(-1),(2),(1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i058:mixedIntCert 3 roots 2 ![(-1),(-2),(-1),(2),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c058:rationalCert 3 roots (maskData 58) (newK 58) (newDual 58):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-1),(-2),(-1),(2),(2)] (0) ![(2),(0),(0),(0)] (by decide) i058
  have S:(fun j:Fin 5=>((![(-1),(-2),(-1),(2),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i059:mixedIntCert 3 roots 2 ![(-1),(1),(2),(2),(-2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c059:rationalCert 3 roots (maskData 59) (newK 59) (newDual 59):=by
  change rationalCert 3 roots ![(-1/2),(1/2),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-1),(1),(2),(2),(-2)] (0) ![(2),(0),(0),(0)] (by decide) i059
  have S:(fun j:Fin 5=>((![(-1),(1),(2),(2),(-2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1/2),(1/2),(1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i060:mixedIntCert 3 roots 2 ![(-1),(1),(2),(2),(-1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c060:rationalCert 3 roots (maskData 60) (newK 60) (newDual 60):=by
  change rationalCert 3 roots ![(-1/2),(1/2),(1),(1),(-1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-1),(1),(2),(2),(-1)] (0) ![(2),(0),(0),(0)] (by decide) i060
  have S:(fun j:Fin 5=>((![(-1),(1),(2),(2),(-1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1/2),(1/2),(1),(1),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i061:mixedIntCert 3 roots 2 ![(-1),(1),(2),(2),(1)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c061:rationalCert 3 roots (maskData 61) (newK 61) (newDual 61):=by
  change rationalCert 3 roots ![(-1/2),(1/2),(1),(1),(1/2)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-1),(1),(2),(2),(1)] (0) ![(2),(0),(0),(0)] (by decide) i061
  have S:(fun j:Fin 5=>((![(-1),(1),(2),(2),(1)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1/2),(1/2),(1),(1),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i062:mixedIntCert 3 roots 2 ![(-1),(1),(2),(2),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c062:rationalCert 3 roots (maskData 62) (newK 62) (newDual 62):=by
  change rationalCert 3 roots ![(-1/2),(1/2),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(-1),(1),(2),(2),(2)] (0) ![(2),(0),(0),(0)] (by decide) i062
  have S:(fun j:Fin 5=>((![(-1),(1),(2),(2),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1/2),(1/2),(1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i063:mixedIntCert 3 roots 5 ![(-1),(-1),(1),(5),(-5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c063:rationalCert 3 roots (maskData 63) (newK 63) (newDual 63):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-1),(-1),(1),(5),(-5)] (0) ![(5),(0),(0),(0)] (by decide) i063
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(5),(-5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1/5),(-1/5),(1/5),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S6
