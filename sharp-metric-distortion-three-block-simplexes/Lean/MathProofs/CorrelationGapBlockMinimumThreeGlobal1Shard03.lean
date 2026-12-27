import MathProofs.CorrelationGapBlockMinimumThreeGlobal1Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S1
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i048:mixedIntCert 3 roots 700 ![(-420),(-700),(-420),(420),(-420)] (1320) ![(141),(0),(559),(-1087)]:=by decide +kernel
theorem c048:rationalCert 3 roots (maskData 48) (newK 48) (newDual 48):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(-3/5)] (66/35) ![(141/700),(0),(559/700),(-1087/700)]
  have H:=mixedIntCert_to_rat roots 700 ![(-420),(-700),(-420),(420),(-420)] (1320) ![(141),(0),(559),(-1087)] (by decide) i048
  have S:(fun j:Fin 5=>((![(-420),(-700),(-420),(420),(-420)]:Fin 5→ℤ) j:ℚ)/((700:ℤ):ℚ))=(![(-3/5),(-1),(-3/5),(3/5),(-3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(141),(0),(559),(-1087)]:Fin 4→ℤ) j:ℚ)/((700:ℤ):ℚ))=(![(141/700),(0),(559/700),(-1087/700)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1320:ℤ):ℚ)/((700:ℤ):ℚ)=(66/35:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i049:mixedIntCert 3 roots 205 ![(-123),(-205),(-123),(123),(123)] (120) ![(157),(0),(48),(-96)]:=by decide +kernel
theorem c049:rationalCert 3 roots (maskData 49) (newK 49) (newDual 49):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(3/5)] (24/41) ![(157/205),(0),(48/205),(-96/205)]
  have H:=mixedIntCert_to_rat roots 205 ![(-123),(-205),(-123),(123),(123)] (120) ![(157),(0),(48),(-96)] (by decide) i049
  have S:(fun j:Fin 5=>((![(-123),(-205),(-123),(123),(123)]:Fin 5→ℤ) j:ℚ)/((205:ℤ):ℚ))=(![(-3/5),(-1),(-3/5),(3/5),(3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(157),(0),(48),(-96)]:Fin 4→ℤ) j:ℚ)/((205:ℤ):ℚ))=(![(157/205),(0),(48/205),(-96/205)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((120:ℤ):ℚ)/((205:ℤ):ℚ)=(24/41:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i050:mixedIntCert 3 roots 5 ![(-3),(-5),(-3),(3),(5)] (8) ![(3),(0),(2),(-4)]:=by decide +kernel
theorem c050:rationalCert 3 roots (maskData 50) (newK 50) (newDual 50):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(1)] (8/5) ![(3/5),(0),(2/5),(-4/5)]
  have H:=mixedIntCert_to_rat roots 5 ![(-3),(-5),(-3),(3),(5)] (8) ![(3),(0),(2),(-4)] (by decide) i050
  have S:(fun j:Fin 5=>((![(-3),(-5),(-3),(3),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-3/5),(-1),(-3/5),(3/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(2),(-4)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(3/5),(0),(2/5),(-4/5)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((8:ℤ):ℚ)/((5:ℤ):ℚ)=(8/5:ℚ):=by norm_num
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


theorem i055:mixedIntCert 3 roots 70 ![(-35),(-70),(-35),(70),(-70)] (160) ![(-2),(0),(72),(-136)]:=by decide +kernel
theorem c055:rationalCert 3 roots (maskData 55) (newK 55) (newDual 55):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(-1)] (16/7) ![(-1/35),(0),(36/35),(-68/35)]
  have H:=mixedIntCert_to_rat roots 70 ![(-35),(-70),(-35),(70),(-70)] (160) ![(-2),(0),(72),(-136)] (by decide) i055
  have S:(fun j:Fin 5=>((![(-35),(-70),(-35),(70),(-70)]:Fin 5→ℤ) j:ℚ)/((70:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(-2),(0),(72),(-136)]:Fin 4→ℤ) j:ℚ)/((70:ℤ):ℚ))=(![(-1/35),(0),(36/35),(-68/35)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((160:ℤ):ℚ)/((70:ℤ):ℚ)=(16/7:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i056:mixedIntCert 3 roots 70 ![(-35),(-70),(-35),(70),(-35)] (120) ![(16),(0),(54),(-102)]:=by decide +kernel
theorem c056:rationalCert 3 roots (maskData 56) (newK 56) (newDual 56):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(-1/2)] (12/7) ![(8/35),(0),(27/35),(-51/35)]
  have H:=mixedIntCert_to_rat roots 70 ![(-35),(-70),(-35),(70),(-35)] (120) ![(16),(0),(54),(-102)] (by decide) i056
  have S:(fun j:Fin 5=>((![(-35),(-70),(-35),(70),(-35)]:Fin 5→ℤ) j:ℚ)/((70:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(16),(0),(54),(-102)]:Fin 4→ℤ) j:ℚ)/((70:ℤ):ℚ))=(![(8/35),(0),(27/35),(-51/35)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((120:ℤ):ℚ)/((70:ℤ):ℚ)=(12/7:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i057:mixedIntCert 3 roots 70 ![(-35),(-70),(-35),(70),(35)] (40) ![(52),(0),(18),(-34)]:=by decide +kernel
theorem c057:rationalCert 3 roots (maskData 57) (newK 57) (newDual 57):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(1/2)] (4/7) ![(26/35),(0),(9/35),(-17/35)]
  have H:=mixedIntCert_to_rat roots 70 ![(-35),(-70),(-35),(70),(35)] (40) ![(52),(0),(18),(-34)] (by decide) i057
  have S:(fun j:Fin 5=>((![(-35),(-70),(-35),(70),(35)]:Fin 5→ℤ) j:ℚ)/((70:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(52),(0),(18),(-34)]:Fin 4→ℤ) j:ℚ)/((70:ℤ):ℚ))=(![(26/35),(0),(9/35),(-17/35)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((40:ℤ):ℚ)/((70:ℤ):ℚ)=(4/7:ℚ):=by norm_num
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


theorem i063:mixedIntCert 3 roots 175 ![(-35),(-35),(35),(175),(-175)] (160) ![(103),(0),(72),(-136)]:=by decide +kernel
theorem c063:rationalCert 3 roots (maskData 63) (newK 63) (newDual 63):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(-1)] (32/35) ![(103/175),(0),(72/175),(-136/175)]
  have H:=mixedIntCert_to_rat roots 175 ![(-35),(-35),(35),(175),(-175)] (160) ![(103),(0),(72),(-136)] (by decide) i063
  have S:(fun j:Fin 5=>((![(-35),(-35),(35),(175),(-175)]:Fin 5→ℤ) j:ℚ)/((175:ℤ):ℚ))=(![(-1/5),(-1/5),(1/5),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(103),(0),(72),(-136)]:Fin 4→ℤ) j:ℚ)/((175:ℤ):ℚ))=(![(103/175),(0),(72/175),(-136/175)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((160:ℤ):ℚ)/((175:ℤ):ℚ)=(32/35:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S1
