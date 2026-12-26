import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
import MathProofs.CorrelationGapBlockMinimumIntCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV26
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def roots:Fin 4 → Triple:=MathProofs.CorrelationGapBlockMinimumGrid.R2.roots 8
def c : Fin 4 → SortedGrid 26:=MathProofs.CorrelationGapBlockMinimumGrid.R2.point 8 (by decide)
def wQ:Fin 4 → ℚ:=![(25/1026),(13/114),(208/513),(26/57)]
theorem c_inj:Function.Injective c:=by unfold c;exact MathProofs.CorrelationGapBlockMinimumGrid.R2.point_inj 8 (by decide)
theorem root_eq (i:Fin 4):toTriple (c i)=roots i:=by simp [c,roots,MathProofs.CorrelationGapBlockMinimumGrid.R2.point,toTriple_tripleToGrid]
theorem w_eq:(fun i=>(wQ i:ℝ))=MathProofs.CorrelationGapBlockMinimumGrid.R2.weight 8:=by funext i;fin_cases i <;> norm_num [wQ,MathProofs.CorrelationGapBlockMinimumGrid.R2.weight,MathProofs.CorrelationGapBlockMinimumGrid.R2.massnum,MathProofs.CorrelationGapBlockMinimumGrid.R2.massden] <;> ring
theorem intcert00:intCert 26 roots ![(-1),(-1),(-1),(-1)] 19 (152) ![(46573),(-64),(576),(-1216)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert00:rationalCert 26 roots ![(-1),(-1),(-1),(-1)] (8) ![(46573/19),(-64/19),(576/19),(-64)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(-1),(-1)] 19 (152) ![(46573),(-64),(576),(-1216)] (by decide) intcert00
  have S:(fun j:Fin 4=>( (![(-1),(-1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(46573),(-64),(576),(-1216)]:Fin 4 → ℤ) j:ℚ)/((19:ℤ):ℚ))=(![(46573/19),(-64/19),(576/19),(-64)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((152:ℤ):ℚ)/((19:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom00:(∑j,(![(46573/19),(-64/19),(576/19),(-64)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert01:intCert 26 roots ![(-1),(-1),(-1),(1)] 19 (152) ![(53437),(-638),(574),(-1178)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert01:rationalCert 26 roots ![(-1),(-1),(-1),(1)] (8) ![(53437/19),(-638/19),(574/19),(-62)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(-1),(1)] 19 (152) ![(53437),(-638),(574),(-1178)] (by decide) intcert01
  have S:(fun j:Fin 4=>( (![(-1),(-1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(53437),(-638),(574),(-1178)]:Fin 4 → ℤ) j:ℚ)/((19:ℤ):ℚ))=(![(53437/19),(-638/19),(574/19),(-62)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((152:ℤ):ℚ)/((19:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom01:(∑j,(![(53437/19),(-638/19),(574/19),(-62)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert02:intCert 26 roots ![(-1),(-1),(1),(-1)] 9 (72) ![(14967),(544),(274),(-612)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert02:rationalCert 26 roots ![(-1),(-1),(1),(-1)] (8) ![(1663),(544/9),(274/9),(-68)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(1),(-1)] 9 (72) ![(14967),(544),(274),(-612)] (by decide) intcert02
  have S:(fun j:Fin 4=>( (![(-1),(-1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(14967),(544),(274),(-612)]:Fin 4 → ℤ) j:ℚ)/((9:ℤ):ℚ))=(![(1663),(544/9),(274/9),(-68)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((72:ℤ):ℚ)/((9:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom02:(∑j,(![(1663),(544/9),(274/9),(-68)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert03:intCert 26 roots ![(-1),(-1),(1),(1)] 171 (1368) ![(346149),(5170),(5188),(-11286)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert03:rationalCert 26 roots ![(-1),(-1),(1),(1)] (8) ![(38461/19),(5170/171),(5188/171),(-66)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(1),(1)] 171 (1368) ![(346149),(5170),(5188),(-11286)] (by decide) intcert03
  have S:(fun j:Fin 4=>( (![(-1),(-1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(346149),(5170),(5188),(-11286)]:Fin 4 → ℤ) j:ℚ)/((171:ℤ):ℚ))=(![(38461/19),(5170/171),(5188/171),(-66)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1368:ℤ):ℚ)/((171:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom03:(∑j,(![(38461/19),(5170/171),(5188/171),(-66)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert04:intCert 26 roots ![(-1),(1),(-1),(-1)] 38 (304) ![(109422),(-1403),(1151),(-2356)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert04:rationalCert 26 roots ![(-1),(1),(-1),(-1)] (8) ![(54711/19),(-1403/38),(1151/38),(-62)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(-1),(-1)] 38 (304) ![(109422),(-1403),(1151),(-2356)] (by decide) intcert04
  have S:(fun j:Fin 4=>( (![(-1),(1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(109422),(-1403),(1151),(-2356)]:Fin 4 → ℤ) j:ℚ)/((38:ℤ):ℚ))=(![(54711/19),(-1403/38),(1151/38),(-62)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((304:ℤ):ℚ)/((38:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom04:(∑j,(![(54711/19),(-1403/38),(1151/38),(-62)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert05:intCert 26 roots ![(-1),(1),(-1),(1)] 38 (304) ![(123150),(-2551),(1147),(-2280)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert05:rationalCert 26 roots ![(-1),(1),(-1),(1)] (8) ![(61575/19),(-2551/38),(1147/38),(-60)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(-1),(1)] 38 (304) ![(123150),(-2551),(1147),(-2280)] (by decide) intcert05
  have S:(fun j:Fin 4=>( (![(-1),(1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(123150),(-2551),(1147),(-2280)]:Fin 4 → ℤ) j:ℚ)/((38:ℤ):ℚ))=(![(61575/19),(-2551/38),(1147/38),(-60)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((304:ℤ):ℚ)/((38:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom05:(∑j,(![(61575/19),(-2551/38),(1147/38),(-60)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert06:intCert 26 roots ![(-1),(1),(1),(-1)] 342 (2736) ![(715230),(9197),(10403),(-22572)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert06:rationalCert 26 roots ![(-1),(1),(1),(-1)] (8) ![(39735/19),(9197/342),(10403/342),(-66)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(1),(-1)] 342 (2736) ![(715230),(9197),(10403),(-22572)] (by decide) intcert06
  have S:(fun j:Fin 4=>( (![(-1),(1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(715230),(9197),(10403),(-22572)]:Fin 4 → ℤ) j:ℚ)/((342:ℤ):ℚ))=(![(39735/19),(9197/342),(10403/342),(-66)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2736:ℤ):ℚ)/((342:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom06:(∑j,(![(39735/19),(9197/342),(10403/342),(-66)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert07:intCert 26 roots ![(-1),(1),(1),(1)] 342 (2736) ![(838782),(-1135),(10367),(-21888)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert07:rationalCert 26 roots ![(-1),(1),(1),(1)] (8) ![(46599/19),(-1135/342),(10367/342),(-64)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(1),(1)] 342 (2736) ![(838782),(-1135),(10367),(-21888)] (by decide) intcert07
  have S:(fun j:Fin 4=>( (![(-1),(1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(838782),(-1135),(10367),(-21888)]:Fin 4 → ℤ) j:ℚ)/((342:ℤ):ℚ))=(![(46599/19),(-1135/342),(10367/342),(-64)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2736:ℤ):ℚ)/((342:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom07:(∑j,(![(46599/19),(-1135/342),(10367/342),(-64)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(-1),(1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert08:intCert 26 roots ![(1),(-1),(-1),(-1)] 342 (2736) ![(838530),(-1169),(10369),(-21888)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert08:rationalCert 26 roots ![(1),(-1),(-1),(-1)] (8) ![(46585/19),(-1169/342),(10369/342),(-64)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(-1),(-1)] 342 (2736) ![(838530),(-1169),(10369),(-21888)] (by decide) intcert08
  have S:(fun j:Fin 4=>( (![(1),(-1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(838530),(-1169),(10369),(-21888)]:Fin 4 → ℤ) j:ℚ)/((342:ℤ):ℚ))=(![(46585/19),(-1169/342),(10369/342),(-64)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2736:ℤ):ℚ)/((342:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom08:(∑j,(![(46585/19),(-1169/342),(10369/342),(-64)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert09:intCert 26 roots ![(1),(-1),(-1),(1)] 342 (2736) ![(962082),(-11501),(10333),(-21204)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert09:rationalCert 26 roots ![(1),(-1),(-1),(1)] (8) ![(53449/19),(-11501/342),(10333/342),(-62)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(-1),(1)] 342 (2736) ![(962082),(-11501),(10333),(-21204)] (by decide) intcert09
  have S:(fun j:Fin 4=>( (![(1),(-1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(962082),(-11501),(10333),(-21204)]:Fin 4 → ℤ) j:ℚ)/((342:ℤ):ℚ))=(![(53449/19),(-11501/342),(10333/342),(-62)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2736:ℤ):ℚ)/((342:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom09:(∑j,(![(53449/19),(-11501/342),(10333/342),(-62)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert10:intCert 26 roots ![(1),(-1),(1),(-1)] 38 (304) ![(63218),(2295),(1157),(-2584)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert10:rationalCert 26 roots ![(1),(-1),(1),(-1)] (8) ![(31609/19),(2295/38),(1157/38),(-68)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(1),(-1)] 38 (304) ![(63218),(2295),(1157),(-2584)] (by decide) intcert10
  have S:(fun j:Fin 4=>( (![(1),(-1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(63218),(2295),(1157),(-2584)]:Fin 4 → ℤ) j:ℚ)/((38:ℤ):ℚ))=(![(31609/19),(2295/38),(1157/38),(-68)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((304:ℤ):ℚ)/((38:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom10:(∑j,(![(31609/19),(2295/38),(1157/38),(-68)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert11:intCert 26 roots ![(1),(-1),(1),(1)] 38 (304) ![(76946),(1147),(1153),(-2508)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert11:rationalCert 26 roots ![(1),(-1),(1),(1)] (8) ![(38473/19),(1147/38),(1153/38),(-66)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(1),(1)] 38 (304) ![(76946),(1147),(1153),(-2508)] (by decide) intcert11
  have S:(fun j:Fin 4=>( (![(1),(-1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(76946),(1147),(1153),(-2508)]:Fin 4 → ℤ) j:ℚ)/((38:ℤ):ℚ))=(![(38473/19),(1147/38),(1153/38),(-66)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((304:ℤ):ℚ)/((38:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom11:(∑j,(![(38473/19),(1147/38),(1153/38),(-66)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert12:intCert 26 roots ![(1),(1),(-1),(-1)] 171 (1368) ![(492507),(-6322),(5180),(-10602)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert12:rationalCert 26 roots ![(1),(1),(-1),(-1)] (8) ![(54723/19),(-6322/171),(5180/171),(-62)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(-1),(-1)] 171 (1368) ![(492507),(-6322),(5180),(-10602)] (by decide) intcert12
  have S:(fun j:Fin 4=>( (![(1),(1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(492507),(-6322),(5180),(-10602)]:Fin 4 → ℤ) j:ℚ)/((171:ℤ):ℚ))=(![(54723/19),(-6322/171),(5180/171),(-62)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1368:ℤ):ℚ)/((171:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom12:(∑j,(![(54723/19),(-6322/171),(5180/171),(-62)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert13:intCert 26 roots ![(1),(1),(-1),(1)] 171 (1368) ![(554283),(-11488),(5162),(-10260)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert13:rationalCert 26 roots ![(1),(1),(-1),(1)] (8) ![(61587/19),(-11488/171),(5162/171),(-60)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(-1),(1)] 171 (1368) ![(554283),(-11488),(5162),(-10260)] (by decide) intcert13
  have S:(fun j:Fin 4=>( (![(1),(1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(554283),(-11488),(5162),(-10260)]:Fin 4 → ℤ) j:ℚ)/((171:ℤ):ℚ))=(![(61587/19),(-11488/171),(5162/171),(-60)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1368:ℤ):ℚ)/((171:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom13:(∑j,(![(61587/19),(-11488/171),(5162/171),(-60)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert14:intCert 26 roots ![(1),(1),(1),(-1)] 19 (152) ![(39747),(510),(578),(-1254)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert14:rationalCert 26 roots ![(1),(1),(1),(-1)] (8) ![(39747/19),(510/19),(578/19),(-66)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(1),(-1)] 19 (152) ![(39747),(510),(578),(-1254)] (by decide) intcert14
  have S:(fun j:Fin 4=>( (![(1),(1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(39747),(510),(578),(-1254)]:Fin 4 → ℤ) j:ℚ)/((19:ℤ):ℚ))=(![(39747/19),(510/19),(578/19),(-66)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((152:ℤ):ℚ)/((19:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom14:(∑j,(![(39747/19),(510/19),(578/19),(-66)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem intcert15:intCert 26 roots ![(1),(1),(1),(1)] 19 (152) ![(46611),(-64),(576),(-1216)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert15:rationalCert 26 roots ![(1),(1),(1),(1)] (8) ![(46611/19),(-64/19),(576/19),(-64)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(1),(1)] 19 (152) ![(46611),(-64),(576),(-1216)] (by decide) intcert15
  have S:(fun j:Fin 4=>( (![(1),(1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(46611),(-64),(576),(-1216)]:Fin 4 → ℤ) j:ℚ)/((19:ℤ):ℚ))=(![(46611/19),(-64/19),(576/19),(-64)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((152:ℤ):ℚ)/((19:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom15:(∑j,(![(46611/19),(-64/19),(576/19),(-64)]:Fin 4 → ℚ) j*momentQ 26 j)≤ (∑j,wQ j*(![(1),(1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(33488/57):=by decide +kernel
theorem certs (s:Fin 4 → Bool):∃k:ℚ,∃a:Fin 4 → ℚ,rationalCert 26 roots (signQ s) k a∧k≤ (8:ℚ)∧
    (∑j,a j*momentQ 26 j)≤ (∑j,wQ j*signQ s j)-k*(33488/57:ℚ):=by
  cases S0:s 0 <;> cases S1:s 1 <;> cases S2:s 2 <;> cases S3:s 3
  · have E:signQ s=![(-1),(-1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(46573/19),(-64/19),(576/19),(-64)],cert00,by norm_num,mom00⟩
  · have E:signQ s=![(-1),(-1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(53437/19),(-638/19),(574/19),(-62)],cert01,by norm_num,mom01⟩
  · have E:signQ s=![(-1),(-1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(1663),(544/9),(274/9),(-68)],cert02,by norm_num,mom02⟩
  · have E:signQ s=![(-1),(-1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(38461/19),(5170/171),(5188/171),(-66)],cert03,by norm_num,mom03⟩
  · have E:signQ s=![(-1),(1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(54711/19),(-1403/38),(1151/38),(-62)],cert04,by norm_num,mom04⟩
  · have E:signQ s=![(-1),(1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(61575/19),(-2551/38),(1147/38),(-60)],cert05,by norm_num,mom05⟩
  · have E:signQ s=![(-1),(1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(39735/19),(9197/342),(10403/342),(-66)],cert06,by norm_num,mom06⟩
  · have E:signQ s=![(-1),(1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(1),(1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(46599/19),(-1135/342),(10367/342),(-64)],cert07,by norm_num,mom07⟩
  · have E:signQ s=![(1),(-1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(46585/19),(-1169/342),(10369/342),(-64)],cert08,by norm_num,mom08⟩
  · have E:signQ s=![(1),(-1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(53449/19),(-11501/342),(10333/342),(-62)],cert09,by norm_num,mom09⟩
  · have E:signQ s=![(1),(-1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(31609/19),(2295/38),(1157/38),(-68)],cert10,by norm_num,mom10⟩
  · have E:signQ s=![(1),(-1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(-1),(1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(38473/19),(1147/38),(1153/38),(-66)],cert11,by norm_num,mom11⟩
  · have E:signQ s=![(1),(1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(54723/19),(-6322/171),(5180/171),(-62)],cert12,by norm_num,mom12⟩
  · have E:signQ s=![(1),(1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(-1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(-1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(-1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(1),(-1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(61587/19),(-11488/171),(5162/171),(-60)],cert13,by norm_num,mom13⟩
  · have E:signQ s=![(1),(1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(1),(1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(39747/19),(510/19),(578/19),(-66)],cert14,by norm_num,mom14⟩
  · have E:signQ s=![(1),(1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(1),(1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(46611/19),(-64/19),(576/19),(-64)],cert15,by norm_num,mom15⟩
theorem minval:sharpMinValue 26=2/3+(33488/57:ℝ)/(26:ℝ)^3:=by norm_num [sharpMinValue]
theorem rigidity (q:Law (Ground 3 26))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 26↔gridProb q=massN c (fun i=>(wQ i:ℝ)):=by
  rw [w_eq]
  exact MathProofs.CorrelationGapBlockMinimumGrid.R2.residue_rigidity 8 (by decide) q hq
theorem upper (q:Law (Ground 3 26))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤ (70304:ℝ)*(expect q coverage-sharpMinValue 26):=by
  have E:=unique_finite_tv_upper (by decide:0 < 26) c c_inj roots root_eq wQ (33488/57:ℚ) (8:ℚ) (by norm_num [minval]) certs q hq
  norm_num at E
  exact E
def witnessRoots:Fin 5 → Triple:=![(0,26,26),(8,8,8),(8,8,9),(8,9,9),(9,9,9)]
def witnessPoint (i:Fin 5):SortedGrid 26:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessQ:Fin 5 → ℚ:=![(25/1026),(46/513),(491/1026),(131/342),(25/1026)]
def witnessWeight (i:Fin 5):ℝ:=(witnessQ i:ℝ)
def witnessSign:Fin 4 → Bool:=![(false),(false),(true),(false)]
theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=(602809/1026:ℝ):=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_reward (j:Fin 5):signReward c witnessSign (witnessPoint j)=(rewardQ roots (signQ witnessSign) (witnessRoots j):ℝ):=by
  rw [←show toTriple (witnessPoint j)=witnessRoots j by simp [witnessPoint,toTriple_tripleToGrid],rewardQ_cast c c_inj roots root_eq]
  simp_rw [signQ_cast,rewardR_sign]
theorem witness_score:(∑x,massN witnessPoint witnessWeight x*signReward c witnessSign x)=(1/171:ℝ):=by
  rw [massN_weighted_sum]
  simp_rw [witness_reward,witnessWeight]
  have E:(∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i))=(1/171:ℚ):=by decide +kernel
  have F:((∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i):ℚ):ℝ)=(1/171:ℝ):=by rw [E];norm_num
  push_cast at F
  exact F
theorem baseline_score:(∑j,(wQ j:ℝ)*signReal (witnessSign j))=(-97/513:ℝ):=by
  have E:(∑j,wQ j*signQ witnessSign j)=(-97/513:ℚ):=by decide +kernel
  have F:((∑j,wQ j*signQ witnessSign j:ℚ):ℝ)=(-97/513:ℝ):=by rw [E];norm_num
  push_cast at F
  simpa only [signQ_cast] using F

theorem sharp:
    ∃q:Law (Ground 3 26),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 26=(25/18032976:ℝ)∧
      tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))=(70304:ℝ)*(expect q coverage-sharpMinValue 26):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight,witnessQ]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 26) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 26) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 26=(25/18032976:ℝ):=by rw [minval];norm_num at P ⊢;linarith
  have U:=upper q hq
  have D:=(signReward_tv c c_inj (gridProb q) (gridProb_nonneg q hq) (fun i=>(wQ i:ℝ))).1 witnessSign
  rw [E,witness_score,baseline_score] at D
  rw [E,G] at U
  refine ⟨q,hq,G,?_⟩
  rw [E,G]
  linarith only [D,U]
#print axioms upper
#print axioms rigidity
#print axioms sharp
end
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV26
