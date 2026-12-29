import MathProofs.CorrelationGapBlockMinimumThreeGlobal2Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i112:mixedIntCert 3 roots 254 ![(254),(-127),(-254),(-127),(-254)] (608) ![(254),(-128),(256),(-448)]:=by decide +kernel
theorem c112:rationalCert 3 roots (maskData 112) (newK 112) (newDual 112):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(-1)] (304/127) ![(1),(-64/127),(128/127),(-224/127)]
  have H:=mixedIntCert_to_rat roots 254 ![(254),(-127),(-254),(-127),(-254)] (608) ![(254),(-128),(256),(-448)] (by decide) i112
  have S:(fun j:Fin 5=>((![(254),(-127),(-254),(-127),(-254)]:Fin 5→ℤ) j:ℚ)/((254:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(254),(-128),(256),(-448)]:Fin 4→ℤ) j:ℚ)/((254:ℤ):ℚ))=(![(1),(-64/127),(128/127),(-224/127)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((608:ℤ):ℚ)/((254:ℤ):ℚ)=(304/127:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i113:mixedIntCert 3 roots 254 ![(254),(-127),(-254),(-127),(-127)] (456) ![(254),(-96),(192),(-336)]:=by decide +kernel
theorem c113:rationalCert 3 roots (maskData 113) (newK 113) (newDual 113):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(-1/2)] (228/127) ![(1),(-48/127),(96/127),(-168/127)]
  have H:=mixedIntCert_to_rat roots 254 ![(254),(-127),(-254),(-127),(-127)] (456) ![(254),(-96),(192),(-336)] (by decide) i113
  have S:(fun j:Fin 5=>((![(254),(-127),(-254),(-127),(-127)]:Fin 5→ℤ) j:ℚ)/((254:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(254),(-96),(192),(-336)]:Fin 4→ℤ) j:ℚ)/((254:ℤ):ℚ))=(![(1),(-48/127),(96/127),(-168/127)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((456:ℤ):ℚ)/((254:ℤ):ℚ)=(228/127:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i114:mixedIntCert 3 roots 254 ![(254),(-127),(-254),(-127),(127)] (152) ![(254),(-32),(64),(-112)]:=by decide +kernel
theorem c114:rationalCert 3 roots (maskData 114) (newK 114) (newDual 114):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(1/2)] (76/127) ![(1),(-16/127),(32/127),(-56/127)]
  have H:=mixedIntCert_to_rat roots 254 ![(254),(-127),(-254),(-127),(127)] (152) ![(254),(-32),(64),(-112)] (by decide) i114
  have S:(fun j:Fin 5=>((![(254),(-127),(-254),(-127),(127)]:Fin 5→ℤ) j:ℚ)/((254:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(254),(-32),(64),(-112)]:Fin 4→ℤ) j:ℚ)/((254:ℤ):ℚ))=(![(1),(-16/127),(32/127),(-56/127)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((152:ℤ):ℚ)/((254:ℤ):ℚ)=(76/127:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i115:mixedIntCert 3 roots 2 ![(2),(-1),(-2),(-1),(2)] (0) ![(2),(0),(0),(0)]:=by decide +kernel
theorem c115:rationalCert 3 roots (maskData 115) (newK 115) (newDual 115):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 2 ![(2),(-1),(-2),(-1),(2)] (0) ![(2),(0),(0),(0)] (by decide) i115
  have S:(fun j:Fin 5=>((![(2),(-1),(-2),(-1),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(-1/2),(-1),(-1/2),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(2),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((2:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i116:mixedIntCert 3 roots 381 ![(381),(-127),(-381),(-381),(-381)] (912) ![(381),(-192),(384),(-672)]:=by decide +kernel
theorem c116:rationalCert 3 roots (maskData 116) (newK 116) (newDual 116):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(-1)] (304/127) ![(1),(-64/127),(128/127),(-224/127)]
  have H:=mixedIntCert_to_rat roots 381 ![(381),(-127),(-381),(-381),(-381)] (912) ![(381),(-192),(384),(-672)] (by decide) i116
  have S:(fun j:Fin 5=>((![(381),(-127),(-381),(-381),(-381)]:Fin 5→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(381),(-192),(384),(-672)]:Fin 4→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(-64/127),(128/127),(-224/127)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((912:ℤ):ℚ)/((381:ℤ):ℚ)=(304/127:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i117:mixedIntCert 3 roots 381 ![(381),(-127),(-381),(-381),(-127)] (608) ![(381),(-128),(256),(-448)]:=by decide +kernel
theorem c117:rationalCert 3 roots (maskData 117) (newK 117) (newDual 117):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(-1/3)] (608/381) ![(1),(-128/381),(256/381),(-448/381)]
  have H:=mixedIntCert_to_rat roots 381 ![(381),(-127),(-381),(-381),(-127)] (608) ![(381),(-128),(256),(-448)] (by decide) i117
  have S:(fun j:Fin 5=>((![(381),(-127),(-381),(-381),(-127)]:Fin 5→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(381),(-128),(256),(-448)]:Fin 4→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(-128/381),(256/381),(-448/381)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((608:ℤ):ℚ)/((381:ℤ):ℚ)=(608/381:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i118:mixedIntCert 3 roots 381 ![(381),(-127),(-381),(-381),(127)] (304) ![(381),(-64),(128),(-224)]:=by decide +kernel
theorem c118:rationalCert 3 roots (maskData 118) (newK 118) (newDual 118):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(1/3)] (304/381) ![(1),(-64/381),(128/381),(-224/381)]
  have H:=mixedIntCert_to_rat roots 381 ![(381),(-127),(-381),(-381),(127)] (304) ![(381),(-64),(128),(-224)] (by decide) i118
  have S:(fun j:Fin 5=>((![(381),(-127),(-381),(-381),(127)]:Fin 5→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(381),(-64),(128),(-224)]:Fin 4→ℤ) j:ℚ)/((381:ℤ):ℚ))=(![(1),(-64/381),(128/381),(-224/381)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((304:ℤ):ℚ)/((381:ℤ):ℚ)=(304/381:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i119:mixedIntCert 3 roots 3 ![(3),(-1),(-3),(-3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c119:rationalCert 3 roots (maskData 119) (newK 119) (newDual 119):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(3),(-1),(-3),(-3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i119
  have S:(fun j:Fin 5=>((![(3),(-1),(-3),(-3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(-1/3),(-1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i120:mixedIntCert 3 roots 71 ![(71),(0),(0),(71),(-71)] (44) ![(71),(-12),(20),(-32)]:=by decide +kernel
theorem c120:rationalCert 3 roots (maskData 120) (newK 120) (newDual 120):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(-1)] (44/71) ![(1),(-12/71),(20/71),(-32/71)]
  have H:=mixedIntCert_to_rat roots 71 ![(71),(0),(0),(71),(-71)] (44) ![(71),(-12),(20),(-32)] (by decide) i120
  have S:(fun j:Fin 5=>((![(71),(0),(0),(71),(-71)]:Fin 5→ℤ) j:ℚ)/((71:ℤ):ℚ))=(![(1),(0),(0),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(71),(-12),(20),(-32)]:Fin 4→ℤ) j:ℚ)/((71:ℤ):ℚ))=(![(1),(-12/71),(20/71),(-32/71)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((44:ℤ):ℚ)/((71:ℤ):ℚ)=(44/71:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i121:mixedIntCert 3 roots 1 ![(1),(0),(0),(1),(0)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c121:rationalCert 3 roots (maskData 121) (newK 121) (newDual 121):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(0)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(0),(0),(1),(0)] (0) ![(1),(0),(0),(0)] (by decide) i121
  have S:(fun j:Fin 5=>((![(1),(0),(0),(1),(0)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(1),(0)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i122:mixedIntCert 3 roots 1 ![(1),(0),(0),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c122:rationalCert 3 roots (maskData 122) (newK 122) (newDual 122):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(1),(0),(0),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i122
  have S:(fun j:Fin 5=>((![(1),(0),(0),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i123:mixedIntCert 3 roots 889 ![(889),(127),(-127),(127),(-889)] (760) ![(889),(-160),(320),(-560)]:=by decide +kernel
theorem c123:rationalCert 3 roots (maskData 123) (newK 123) (newDual 123):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(-1)] (760/889) ![(1),(-160/889),(320/889),(-80/127)]
  have H:=mixedIntCert_to_rat roots 889 ![(889),(127),(-127),(127),(-889)] (760) ![(889),(-160),(320),(-560)] (by decide) i123
  have S:(fun j:Fin 5=>((![(889),(127),(-127),(127),(-889)]:Fin 5→ℤ) j:ℚ)/((889:ℤ):ℚ))=(![(1),(1/7),(-1/7),(1/7),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(889),(-160),(320),(-560)]:Fin 4→ℤ) j:ℚ)/((889:ℤ):ℚ))=(![(1),(-160/889),(320/889),(-80/127)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((760:ℤ):ℚ)/((889:ℤ):ℚ)=(760/889:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i124:mixedIntCert 3 roots 7 ![(7),(1),(-1),(1),(-1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c124:rationalCert 3 roots (maskData 124) (newK 124) (newDual 124):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(-1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(7),(1),(-1),(1),(-1)] (0) ![(7),(0),(0),(0)] (by decide) i124
  have S:(fun j:Fin 5=>((![(7),(1),(-1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(1/7),(-1/7),(1/7),(-1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i125:mixedIntCert 3 roots 7 ![(7),(1),(-1),(1),(1)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c125:rationalCert 3 roots (maskData 125) (newK 125) (newDual 125):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(1/7)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(7),(1),(-1),(1),(1)] (0) ![(7),(0),(0),(0)] (by decide) i125
  have S:(fun j:Fin 5=>((![(7),(1),(-1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(1/7),(-1/7),(1/7),(1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i126:mixedIntCert 3 roots 7 ![(7),(1),(-1),(1),(7)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c126:rationalCert 3 roots (maskData 126) (newK 126) (newDual 126):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(7),(1),(-1),(1),(7)] (0) ![(7),(0),(0),(0)] (by decide) i126
  have S:(fun j:Fin 5=>((![(7),(1),(-1),(1),(7)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(1/7),(-1/7),(1/7),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i127:mixedIntCert 3 roots 635 ![(635),(127),(-127),(-127),(-635)] (608) ![(635),(-128),(256),(-448)]:=by decide +kernel
theorem c127:rationalCert 3 roots (maskData 127) (newK 127) (newDual 127):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(-1)] (608/635) ![(1),(-128/635),(256/635),(-448/635)]
  have H:=mixedIntCert_to_rat roots 635 ![(635),(127),(-127),(-127),(-635)] (608) ![(635),(-128),(256),(-448)] (by decide) i127
  have S:(fun j:Fin 5=>((![(635),(127),(-127),(-127),(-635)]:Fin 5→ℤ) j:ℚ)/((635:ℤ):ℚ))=(![(1),(1/5),(-1/5),(-1/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(635),(-128),(256),(-448)]:Fin 4→ℤ) j:ℚ)/((635:ℤ):ℚ))=(![(1),(-128/635),(256/635),(-448/635)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((608:ℤ):ℚ)/((635:ℤ):ℚ)=(608/635:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
