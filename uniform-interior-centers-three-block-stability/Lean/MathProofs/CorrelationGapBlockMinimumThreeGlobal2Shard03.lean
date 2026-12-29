import MathProofs.CorrelationGapBlockMinimumThreeGlobal2Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i048:mixedIntCert 3 roots 345 ![(-207),(-345),(-207),(207),(-207)] (624) ![(114),(-31),(262),(-493)]:=by decide +kernel
theorem c048:rationalCert 3 roots (maskData 48) (newK 48) (newDual 48):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(-3/5)] (208/115) ![(38/115),(-31/345),(262/345),(-493/345)]
  have H:=mixedIntCert_to_rat roots 345 ![(-207),(-345),(-207),(207),(-207)] (624) ![(114),(-31),(262),(-493)] (by decide) i048
  have S:(fun j:Fin 5=>((![(-207),(-345),(-207),(207),(-207)]:Fin 5→ℤ) j:ℚ)/((345:ℤ):ℚ))=(![(-3/5),(-1),(-3/5),(3/5),(-3/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(114),(-31),(262),(-493)]:Fin 4→ℤ) j:ℚ)/((345:ℤ):ℚ))=(![(38/115),(-31/345),(262/345),(-493/345)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((624:ℤ):ℚ)/((345:ℤ):ℚ)=(208/115:ℚ):=by norm_num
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


theorem i055:mixedIntCert 3 roots 138 ![(-69),(-138),(-69),(138),(-138)] (288) ![(42),(-32),(128),(-224)]:=by decide +kernel
theorem c055:rationalCert 3 roots (maskData 55) (newK 55) (newDual 55):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(-1)] (48/23) ![(7/23),(-16/69),(64/69),(-112/69)]
  have H:=mixedIntCert_to_rat roots 138 ![(-69),(-138),(-69),(138),(-138)] (288) ![(42),(-32),(128),(-224)] (by decide) i055
  have S:(fun j:Fin 5=>((![(-69),(-138),(-69),(138),(-138)]:Fin 5→ℤ) j:ℚ)/((138:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(42),(-32),(128),(-224)]:Fin 4→ℤ) j:ℚ)/((138:ℤ):ℚ))=(![(7/23),(-16/69),(64/69),(-112/69)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((288:ℤ):ℚ)/((138:ℤ):ℚ)=(48/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i056:mixedIntCert 3 roots 46 ![(-23),(-46),(-23),(46),(-23)] (72) ![(22),(-8),(32),(-56)]:=by decide +kernel
theorem c056:rationalCert 3 roots (maskData 56) (newK 56) (newDual 56):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(-1/2)] (36/23) ![(11/23),(-4/23),(16/23),(-28/23)]
  have H:=mixedIntCert_to_rat roots 46 ![(-23),(-46),(-23),(46),(-23)] (72) ![(22),(-8),(32),(-56)] (by decide) i056
  have S:(fun j:Fin 5=>((![(-23),(-46),(-23),(46),(-23)]:Fin 5→ℤ) j:ℚ)/((46:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(22),(-8),(32),(-56)]:Fin 4→ℤ) j:ℚ)/((46:ℤ):ℚ))=(![(11/23),(-4/23),(16/23),(-28/23)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((72:ℤ):ℚ)/((46:ℤ):ℚ)=(36/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i057:mixedIntCert 3 roots 138 ![(-69),(-138),(-69),(138),(69)] (72) ![(114),(-8),(32),(-56)]:=by decide +kernel
theorem c057:rationalCert 3 roots (maskData 57) (newK 57) (newDual 57):=by
  change rationalCert 3 roots ![(-1/2),(-1),(-1/2),(1),(1/2)] (12/23) ![(19/23),(-4/69),(16/69),(-28/69)]
  have H:=mixedIntCert_to_rat roots 138 ![(-69),(-138),(-69),(138),(69)] (72) ![(114),(-8),(32),(-56)] (by decide) i057
  have S:(fun j:Fin 5=>((![(-69),(-138),(-69),(138),(69)]:Fin 5→ℤ) j:ℚ)/((138:ℤ):ℚ))=(![(-1/2),(-1),(-1/2),(1),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(114),(-8),(32),(-56)]:Fin 4→ℤ) j:ℚ)/((138:ℤ):ℚ))=(![(19/23),(-4/69),(16/69),(-28/69)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((72:ℤ):ℚ)/((138:ℤ):ℚ)=(12/23:ℚ):=by norm_num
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


theorem i063:mixedIntCert 3 roots 345 ![(-69),(-69),(69),(345),(-345)] (288) ![(249),(-32),(128),(-224)]:=by decide +kernel
theorem c063:rationalCert 3 roots (maskData 63) (newK 63) (newDual 63):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(-1)] (96/115) ![(83/115),(-32/345),(128/345),(-224/345)]
  have H:=mixedIntCert_to_rat roots 345 ![(-69),(-69),(69),(345),(-345)] (288) ![(249),(-32),(128),(-224)] (by decide) i063
  have S:(fun j:Fin 5=>((![(-69),(-69),(69),(345),(-345)]:Fin 5→ℤ) j:ℚ)/((345:ℤ):ℚ))=(![(-1/5),(-1/5),(1/5),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(249),(-32),(128),(-224)]:Fin 4→ℤ) j:ℚ)/((345:ℤ):ℚ))=(![(83/115),(-32/345),(128/345),(-224/345)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((288:ℤ):ℚ)/((345:ℤ):ℚ)=(96/115:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
