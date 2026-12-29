import MathProofs.CorrelationGapBlockMinimumThreeGlobal2Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem i000:mixedIntCert 3 roots 41 ![(-41),(-41),(-41),(-41),(-41)] (120) ![(-7),(0),(48),(-96)]:=by decide +kernel
theorem c000:rationalCert 3 roots (maskData 0) (newK 0) (newDual 0):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(-1),(-1)] (120/41) ![(-7/41),(0),(48/41),(-96/41)]
  have H:=mixedIntCert_to_rat roots 41 ![(-41),(-41),(-41),(-41),(-41)] (120) ![(-7),(0),(48),(-96)] (by decide) i000
  have S:(fun j:Fin 5=>((![(-41),(-41),(-41),(-41),(-41)]:Fin 5→ℤ) j:ℚ)/((41:ℤ):ℚ))=(![(-1),(-1),(-1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(-7),(0),(48),(-96)]:Fin 4→ℤ) j:ℚ)/((41:ℤ):ℚ))=(![(-7/41),(0),(48/41),(-96/41)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((120:ℤ):ℚ)/((41:ℤ):ℚ)=(120/41:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i001:mixedIntCert 3 roots 1 ![(-1),(-1),(-1),(-1),(1)] (8) ![(-1),(0),(2),(-4)]:=by decide +kernel
theorem c001:rationalCert 3 roots (maskData 1) (newK 1) (newDual 1):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(-1),(1)] (8) ![(-1),(0),(2),(-4)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(-1),(-1),(1)] (8) ![(-1),(0),(2),(-4)] (by decide) i001
  have S:(fun j:Fin 5=>((![(-1),(-1),(-1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(-1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(-1),(0),(2),(-4)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(0),(2),(-4)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((8:ℤ):ℚ)/((1:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i002:mixedIntCert 3 roots 69 ![(-69),(-69),(-69),(69),(-69)] (144) ![(21),(-16),(64),(-112)]:=by decide +kernel
theorem c002:rationalCert 3 roots (maskData 2) (newK 2) (newDual 2):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(1),(-1)] (48/23) ![(7/23),(-16/69),(64/69),(-112/69)]
  have H:=mixedIntCert_to_rat roots 69 ![(-69),(-69),(-69),(69),(-69)] (144) ![(21),(-16),(64),(-112)] (by decide) i002
  have S:(fun j:Fin 5=>((![(-69),(-69),(-69),(69),(-69)]:Fin 5→ℤ) j:ℚ)/((69:ℤ):ℚ))=(![(-1),(-1),(-1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(21),(-16),(64),(-112)]:Fin 4→ℤ) j:ℚ)/((69:ℤ):ℚ))=(![(7/23),(-16/69),(64/69),(-112/69)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((144:ℤ):ℚ)/((69:ℤ):ℚ)=(48/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i003:mixedIntCert 3 roots 1 ![(-1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c003:rationalCert 3 roots (maskData 3) (newK 3) (newDual 3):=by
  change rationalCert 3 roots ![(-1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i003
  have S:(fun j:Fin 5=>((![(-1),(-1),(-1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(-1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i004:mixedIntCert 3 roots 276 ![(-276),(-276),(-138),(138),(-276)] (624) ![(45),(-31),(262),(-493)]:=by decide +kernel
theorem c004:rationalCert 3 roots (maskData 4) (newK 4) (newDual 4):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(-1)] (52/23) ![(15/92),(-31/276),(131/138),(-493/276)]
  have H:=mixedIntCert_to_rat roots 276 ![(-276),(-276),(-138),(138),(-276)] (624) ![(45),(-31),(262),(-493)] (by decide) i004
  have S:(fun j:Fin 5=>((![(-276),(-276),(-138),(138),(-276)]:Fin 5→ℤ) j:ℚ)/((276:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(45),(-31),(262),(-493)]:Fin 4→ℤ) j:ℚ)/((276:ℤ):ℚ))=(![(15/92),(-31/276),(131/138),(-493/276)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((624:ℤ):ℚ)/((276:ℤ):ℚ)=(52/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i005:mixedIntCert 3 roots 92 ![(-92),(-92),(-46),(46),(-46)] (160) ![(31),(-5),(66),(-127)]:=by decide +kernel
theorem c005:rationalCert 3 roots (maskData 5) (newK 5) (newDual 5):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(-1/2)] (40/23) ![(31/92),(-5/92),(33/46),(-127/92)]
  have H:=mixedIntCert_to_rat roots 92 ![(-92),(-92),(-46),(46),(-46)] (160) ![(31),(-5),(66),(-127)] (by decide) i005
  have S:(fun j:Fin 5=>((![(-92),(-92),(-46),(46),(-46)]:Fin 5→ℤ) j:ℚ)/((92:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(-1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(31),(-5),(66),(-127)]:Fin 4→ℤ) j:ℚ)/((92:ℤ):ℚ))=(![(31/92),(-5/92),(33/46),(-127/92)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((160:ℤ):ℚ)/((92:ℤ):ℚ)=(40/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i006:mixedIntCert 3 roots 82 ![(-82),(-82),(-41),(41),(41)] (60) ![(58),(0),(24),(-48)]:=by decide +kernel
theorem c006:rationalCert 3 roots (maskData 6) (newK 6) (newDual 6):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(1/2)] (30/41) ![(29/41),(0),(12/41),(-24/41)]
  have H:=mixedIntCert_to_rat roots 82 ![(-82),(-82),(-41),(41),(41)] (60) ![(58),(0),(24),(-48)] (by decide) i006
  have S:(fun j:Fin 5=>((![(-82),(-82),(-41),(41),(41)]:Fin 5→ℤ) j:ℚ)/((82:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(1/2)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(58),(0),(24),(-48)]:Fin 4→ℤ) j:ℚ)/((82:ℤ):ℚ))=(![(29/41),(0),(12/41),(-24/41)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((60:ℤ):ℚ)/((82:ℤ):ℚ)=(30/41:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i007:mixedIntCert 3 roots 2 ![(-2),(-2),(-1),(1),(2)] (4) ![(1),(0),(1),(-2)]:=by decide +kernel
theorem c007:rationalCert 3 roots (maskData 7) (newK 7) (newDual 7):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/2),(1/2),(1)] (2) ![(1/2),(0),(1/2),(-1)]
  have H:=mixedIntCert_to_rat roots 2 ![(-2),(-2),(-1),(1),(2)] (4) ![(1),(0),(1),(-2)] (by decide) i007
  have S:(fun j:Fin 5=>((![(-2),(-2),(-1),(1),(2)]:Fin 5→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(-1),(-1),(-1/2),(1/2),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(1),(-2)]:Fin 4→ℤ) j:ℚ)/((2:ℤ):ℚ))=(![(1/2),(0),(1/2),(-1)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((4:ℤ):ℚ)/((2:ℤ):ℚ)=(2:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i008:mixedIntCert 3 roots 69 ![(-69),(-69),(-23),(69),(-69)] (144) ![(21),(-16),(64),(-112)]:=by decide +kernel
theorem c008:rationalCert 3 roots (maskData 8) (newK 8) (newDual 8):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(-1)] (48/23) ![(7/23),(-16/69),(64/69),(-112/69)]
  have H:=mixedIntCert_to_rat roots 69 ![(-69),(-69),(-23),(69),(-69)] (144) ![(21),(-16),(64),(-112)] (by decide) i008
  have S:(fun j:Fin 5=>((![(-69),(-69),(-23),(69),(-69)]:Fin 5→ℤ) j:ℚ)/((69:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(21),(-16),(64),(-112)]:Fin 4→ℤ) j:ℚ)/((69:ℤ):ℚ))=(![(7/23),(-16/69),(64/69),(-112/69)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((144:ℤ):ℚ)/((69:ℤ):ℚ)=(48/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i009:mixedIntCert 3 roots 207 ![(-207),(-207),(-69),(207),(-69)] (288) ![(111),(-32),(128),(-224)]:=by decide +kernel
theorem c009:rationalCert 3 roots (maskData 9) (newK 9) (newDual 9):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(-1/3)] (32/23) ![(37/69),(-32/207),(128/207),(-224/207)]
  have H:=mixedIntCert_to_rat roots 207 ![(-207),(-207),(-69),(207),(-69)] (288) ![(111),(-32),(128),(-224)] (by decide) i009
  have S:(fun j:Fin 5=>((![(-207),(-207),(-69),(207),(-69)]:Fin 5→ℤ) j:ℚ)/((207:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(-1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(111),(-32),(128),(-224)]:Fin 4→ℤ) j:ℚ)/((207:ℤ):ℚ))=(![(37/69),(-32/207),(128/207),(-224/207)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((288:ℤ):ℚ)/((207:ℤ):ℚ)=(32/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i010:mixedIntCert 3 roots 207 ![(-207),(-207),(-69),(207),(69)] (144) ![(159),(-16),(64),(-112)]:=by decide +kernel
theorem c010:rationalCert 3 roots (maskData 10) (newK 10) (newDual 10):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(1/3)] (16/23) ![(53/69),(-16/207),(64/207),(-112/207)]
  have H:=mixedIntCert_to_rat roots 207 ![(-207),(-207),(-69),(207),(69)] (144) ![(159),(-16),(64),(-112)] (by decide) i010
  have S:(fun j:Fin 5=>((![(-207),(-207),(-69),(207),(69)]:Fin 5→ℤ) j:ℚ)/((207:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(1/3)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(159),(-16),(64),(-112)]:Fin 4→ℤ) j:ℚ)/((207:ℤ):ℚ))=(![(53/69),(-16/207),(64/207),(-112/207)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((144:ℤ):ℚ)/((207:ℤ):ℚ)=(16/23:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i011:mixedIntCert 3 roots 3 ![(-3),(-3),(-1),(3),(3)] (0) ![(3),(0),(0),(0)]:=by decide +kernel
theorem c011:rationalCert 3 roots (maskData 11) (newK 11) (newDual 11):=by
  change rationalCert 3 roots ![(-1),(-1),(-1/3),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 3 ![(-3),(-3),(-1),(3),(3)] (0) ![(3),(0),(0),(0)] (by decide) i011
  have S:(fun j:Fin 5=>((![(-3),(-3),(-1),(3),(3)]:Fin 5→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(-1),(-1),(-1/3),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(3),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((3:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((3:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i012:mixedIntCert 3 roots 1 ![(-1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c012:rationalCert 3 roots (maskData 12) (newK 12) (newDual 12):=by
  change rationalCert 3 roots ![(-1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(1),(-1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i012
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(-1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(1),(-1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i013:mixedIntCert 3 roots 1 ![(-1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c013:rationalCert 3 roots (maskData 13) (newK 13) (newDual 13):=by
  change rationalCert 3 roots ![(-1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i013
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(-1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(1),(-1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i014:mixedIntCert 3 roots 1 ![(-1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c014:rationalCert 3 roots (maskData 14) (newK 14) (newDual 14):=by
  change rationalCert 3 roots ![(-1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(1),(1),(-1)] (0) ![(1),(0),(0),(0)] (by decide) i014
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(1),(-1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(1),(1),(-1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H


theorem i015:mixedIntCert 3 roots 1 ![(-1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem c015:rationalCert 3 roots (maskData 15) (newK 15) (newDual 15):=by
  change rationalCert 3 roots ![(-1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  have H:=mixedIntCert_to_rat roots 1 ![(-1),(-1),(1),(1),(1)] (0) ![(1),(0),(0),(0)] (by decide) i015
  have S:(fun j:Fin 5=>((![(-1),(-1),(1),(1),(1)]:Fin 5→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(-1),(-1),(1),(1),(1)]:Fin 5→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>((![(1),(0),(0),(0)]:Fin 4→ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1),(0),(0),(0)]:Fin 4→ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((0:ℤ):ℚ)/((1:ℤ):ℚ)=(0:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S2
