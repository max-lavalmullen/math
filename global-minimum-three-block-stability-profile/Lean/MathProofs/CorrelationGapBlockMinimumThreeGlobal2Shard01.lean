import MathProofs.CorrelationGapBlockMinimumThreeGlobal2Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i016:mixedIntCert 3 roots 69 ![(-69),(-23),(23),(69),(-69)] (72) ![(45),(-8),(32),(-56)]:=by decide +kernel
theorem c016:rationalCert 3 roots (maskData 16) (newK 16) (newDual 16):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(-1)] (24/23) ![(15/23),(-8/69),(32/69),(-56/69)]
  have H:=mixedIntCert_to_rat roots 69 ![(-69),(-23),(23),(69),(-69)] (72) ![(45),(-8),(32),(-56)] (by decide) i016
  have S:(fun j:Fin 5=>((![(-69),(-23),(23),(69),(-69)]:Fin 5→ℤ) j:ℚ)/((69:ℤ):ℚ))=(![(-1),(-1/3),(1/3),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(45),(-8),(32),(-56)]:Fin 4→ℤ) j:ℚ)/((69:ℤ):ℚ))=(![(15/23),(-8/69),(32/69),(-56/69)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((72:ℤ):ℚ)/((69:ℤ):ℚ)=(24/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i017:mixedIntCert 3 roots 207 ![(-207),(-69),(69),(207),(-69)] (72) ![(183),(-8),(32),(-56)]:=by decide +kernel
theorem c017:rationalCert 3 roots (maskData 17) (newK 17) (newDual 17):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(-1/3)] (8/23) ![(61/69),(-8/207),(32/207),(-56/207)]
  have H:=mixedIntCert_to_rat roots 207 ![(-207),(-69),(69),(207),(-69)] (72) ![(183),(-8),(32),(-56)] (by decide) i017
  have S:(fun j:Fin 5=>((![(-207),(-69),(69),(207),(-69)]:Fin 5→ℤ) j:ℚ)/((207:ℤ):ℚ))=(![(-1),(-1/3),(1/3),(1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(183),(-8),(32),(-56)]:Fin 4→ℤ) j:ℚ)/((207:ℤ):ℚ))=(![(61/69),(-8/207),(32/207),(-56/207)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((72:ℤ):ℚ)/((207:ℤ):ℚ)=(8/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i018:mixedIntCert 3 roots 3 ![(-3),(-1),(1),(3),(1)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c018:rationalCert 3 roots (maskData 18) (newK 18) (newDual 18):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(1/3)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-1),(1),(3),(1)] (0) ![(3),(0),(0),(0)] (by decide) i018
  have S:(fun j:Fin 5=>((![(-3),(-1),(1),(3),(1)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1/3),(1/3),(1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i019:mixedIntCert 3 roots 3 ![(-3),(-1),(1),(3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c019:rationalCert 3 roots (maskData 19) (newK 19) (newDual 19):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-1),(1),(3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i019
  have S:(fun j:Fin 5=>((![(-3),(-1),(1),(3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1/3),(1/3),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i020:mixedIntCert 3 roots 205 ![(-205),(-41),(41),(41),(-205)] (240) ![(109),(0),(96),(-192)]:=by decide +kernel
theorem c020:rationalCert 3 roots (maskData 20) (newK 20) (newDual 20):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(-1)] (48/41) ![(109/205),(0),(96/205),(-192/205)]
  have H:=mixedIntCert_to_rat roots 205 ![(-205),(-41),(41),(41),(-205)] (240) ![(109),(0),(96),(-192)] (by decide) i020
  have S:(fun j:Fin 5=>((![(-205),(-41),(41),(41),(-205)]:Fin 5→ℤ) j:ℚ)/((205:ℤ):ℚ))=(![(-1),(-1/5),(1/5),(1/5),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(109),(0),(96),(-192)]:Fin 4→ℤ) j:ℚ)/((205:ℤ):ℚ))=(![(109/205),(0),(96/205),(-192/205)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((240:ℤ):ℚ)/((205:ℤ):ℚ)=(48/41:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i021:mixedIntCert 3 roots 205 ![(-205),(-41),(41),(41),(-41)] (80) ![(173),(0),(32),(-64)]:=by decide +kernel
theorem c021:rationalCert 3 roots (maskData 21) (newK 21) (newDual 21):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(-1/5)] (16/41) ![(173/205),(0),(32/205),(-64/205)]
  have H:=mixedIntCert_to_rat roots 205 ![(-205),(-41),(41),(41),(-41)] (80) ![(173),(0),(32),(-64)] (by decide) i021
  have S:(fun j:Fin 5=>((![(-205),(-41),(41),(41),(-41)]:Fin 5→ℤ) j:ℚ)/((205:ℤ):ℚ))=(![(-1),(-1/5),(1/5),(1/5),(-1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(173),(0),(32),(-64)]:Fin 4→ℤ) j:ℚ)/((205:ℤ):ℚ))=(![(173/205),(0),(32/205),(-64/205)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((80:ℤ):ℚ)/((205:ℤ):ℚ)=(16/41:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i022:mixedIntCert 3 roots 5 ![(-5),(-1),(1),(1),(1)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c022:rationalCert 3 roots (maskData 22) (newK 22) (newDual 22):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(1/5)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-5),(-1),(1),(1),(1)] (0) ![(5),(0),(0),(0)] (by decide) i022
  have S:(fun j:Fin 5=>((![(-5),(-1),(1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1),(-1/5),(1/5),(1/5),(1/5)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i023:mixedIntCert 3 roots 5 ![(-5),(-1),(1),(1),(5)] (0) ![(5),(0),(0),(0)]:=by decide +kernel
theorem c023:rationalCert 3 roots (maskData 23) (newK 23) (newDual 23):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 5 ![(-5),(-1),(1),(1),(5)] (0) ![(5),(0),(0),(0)] (by decide) i023
  have S:(fun j:Fin 5=>((![(-5),(-1),(1),(1),(5)]:Fin 5→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(-1),(-1/5),(1/5),(1/5),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(5),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((5:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((5:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i024:mixedIntCert 3 roots 287 ![(-287),(-41),(41),(-41),(-287)] (360) ![(143),(0),(144),(-288)]:=by decide +kernel
theorem c024:rationalCert 3 roots (maskData 24) (newK 24) (newDual 24):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(-1)] (360/287) ![(143/287),(0),(144/287),(-288/287)]
  have H:=mixedIntCert_to_rat roots 287 ![(-287),(-41),(41),(-41),(-287)] (360) ![(143),(0),(144),(-288)] (by decide) i024
  have S:(fun j:Fin 5=>((![(-287),(-41),(41),(-41),(-287)]:Fin 5→ℤ) j:ℚ)/((287:ℤ):ℚ))=(![(-1),(-1/7),(1/7),(-1/7),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(143),(0),(144),(-288)]:Fin 4→ℤ) j:ℚ)/((287:ℤ):ℚ))=(![(143/287),(0),(144/287),(-288/287)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((360:ℤ):ℚ)/((287:ℤ):ℚ)=(360/287:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i025:mixedIntCert 3 roots 287 ![(-287),(-41),(41),(-41),(-41)] (120) ![(239),(0),(48),(-96)]:=by decide +kernel
theorem c025:rationalCert 3 roots (maskData 25) (newK 25) (newDual 25):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(-1/7)] (120/287) ![(239/287),(0),(48/287),(-96/287)]
  have H:=mixedIntCert_to_rat roots 287 ![(-287),(-41),(41),(-41),(-41)] (120) ![(239),(0),(48),(-96)] (by decide) i025
  have S:(fun j:Fin 5=>((![(-287),(-41),(41),(-41),(-41)]:Fin 5→ℤ) j:ℚ)/((287:ℤ):ℚ))=(![(-1),(-1/7),(1/7),(-1/7),(-1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(239),(0),(48),(-96)]:Fin 4→ℤ) j:ℚ)/((287:ℤ):ℚ))=(![(239/287),(0),(48/287),(-96/287)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((120:ℤ):ℚ)/((287:ℤ):ℚ)=(120/287:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i026:mixedIntCert 3 roots 287 ![(-287),(-41),(41),(-41),(41)] (40) ![(271),(0),(16),(-32)]:=by decide +kernel
theorem c026:rationalCert 3 roots (maskData 26) (newK 26) (newDual 26):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(1/7)] (40/287) ![(271/287),(0),(16/287),(-32/287)]
  have H:=mixedIntCert_to_rat roots 287 ![(-287),(-41),(41),(-41),(41)] (40) ![(271),(0),(16),(-32)] (by decide) i026
  have S:(fun j:Fin 5=>((![(-287),(-41),(41),(-41),(41)]:Fin 5→ℤ) j:ℚ)/((287:ℤ):ℚ))=(![(-1),(-1/7),(1/7),(-1/7),(1/7)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(271),(0),(16),(-32)]:Fin 4→ℤ) j:ℚ)/((287:ℤ):ℚ))=(![(271/287),(0),(16/287),(-32/287)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((40:ℤ):ℚ)/((287:ℤ):ℚ)=(40/287:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i027:mixedIntCert 3 roots 7 ![(-7),(-1),(1),(-1),(7)] (0) ![(7),(0),(0),(0)]:=by decide +kernel
theorem c027:rationalCert 3 roots (maskData 27) (newK 27) (newDual 27):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 7 ![(-7),(-1),(1),(-1),(7)] (0) ![(7),(0),(0),(0)] (by decide) i027
  have S:(fun j:Fin 5=>((![(-7),(-1),(1),(-1),(7)]:Fin 5→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(-1),(-1/7),(1/7),(-1/7),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(7),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((7:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i028:mixedIntCert 3 roots 41 ![(-41),(0),(0),(-41),(-41)] (60) ![(17),(0),(24),(-48)]:=by decide +kernel
theorem c028:rationalCert 3 roots (maskData 28) (newK 28) (newDual 28):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(-1)] (60/41) ![(17/41),(0),(24/41),(-48/41)]
  have H:=mixedIntCert_to_rat roots 41 ![(-41),(0),(0),(-41),(-41)] (60) ![(17),(0),(24),(-48)] (by decide) i028
  have S:(fun j:Fin 5=>((![(-41),(0),(0),(-41),(-41)]:Fin 5→ℤ) j:ℚ)/((41:ℤ):ℚ))=(![(-1),(0),(0),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(17),(0),(24),(-48)]:Fin 4→ℤ) j:ℚ)/((41:ℤ):ℚ))=(![(17/41),(0),(24/41),(-48/41)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((60:ℤ):ℚ)/((41:ℤ):ℚ)=(60/41:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i029:mixedIntCert 3 roots 41 ![(-41),(0),(0),(-41),(0)] (20) ![(33),(0),(8),(-16)]:=by decide +kernel
theorem c029:rationalCert 3 roots (maskData 29) (newK 29) (newDual 29):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(0)] (20/41) ![(33/41),(0),(8/41),(-16/41)]
  have H:=mixedIntCert_to_rat roots 41 ![(-41),(0),(0),(-41),(0)] (20) ![(33),(0),(8),(-16)] (by decide) i029
  have S:(fun j:Fin 5=>((![(-41),(0),(0),(-41),(0)]:Fin 5→ℤ) j:ℚ)/((41:ℤ):ℚ))=(![(-1),(0),(0),(-1),(0)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(33),(0),(8),(-16)]:Fin 4→ℤ) j:ℚ)/((41:ℤ):ℚ))=(![(33/41),(0),(8/41),(-16/41)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((20:ℤ):ℚ)/((41:ℤ):ℚ)=(20/41:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i030:mixedIntCert 3 roots 1 ![(-1),(0),(0),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c030:rationalCert 3 roots (maskData 30) (newK 30) (newDual 30):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(0),(0),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i030
  have S:(fun j:Fin 5=>((![(-1),(0),(0),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(0),(0),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i031:mixedIntCert 3 roots 3 ![(-3),(1),(3),(3),(-3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c031:rationalCert 3 roots (maskData 31) (newK 31) (newDual 31):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(1),(3),(3),(-3)] (0) ![(3),(0),(0),(0)] (by decide) i031
  have S:(fun j:Fin 5=>((![(-3),(1),(3),(3),(-3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(1/3),(1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
