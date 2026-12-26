import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
import MathProofs.CorrelationGapBlockMinimumIntCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV20
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def roots:Fin 4 → Triple:=MathProofs.CorrelationGapBlockMinimumGrid.R2.roots 6
def c : Fin 4 → SortedGrid 20:=MathProofs.CorrelationGapBlockMinimumGrid.R2.point 6 (by decide)
def wQ:Fin 4 → ℚ:=![(19/609),(10/87),(80/203),(40/87)]
theorem c_inj:Function.Injective c:=by unfold c;exact MathProofs.CorrelationGapBlockMinimumGrid.R2.point_inj 6 (by decide)
theorem root_eq (i:Fin 4):toTriple (c i)=roots i:=by simp [c,roots,MathProofs.CorrelationGapBlockMinimumGrid.R2.point,toTriple_tripleToGrid]
theorem w_eq:(fun i=>(wQ i:ℝ))=MathProofs.CorrelationGapBlockMinimumGrid.R2.weight 6:=by funext i;fin_cases i <;> norm_num [wQ,MathProofs.CorrelationGapBlockMinimumGrid.R2.weight,MathProofs.CorrelationGapBlockMinimumGrid.R2.massnum,MathProofs.CorrelationGapBlockMinimumGrid.R2.massden] <;> ring
theorem intcert00:intCert 20 roots ![(-1),(-1),(-1),(-1)] 29 (232) ![(34531),(-384),(672),(-1392)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert00:rationalCert 20 roots ![(-1),(-1),(-1),(-1)] (8) ![(34531/29),(-384/29),(672/29),(-48)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(-1),(-1)] 29 (232) ![(34531),(-384),(672),(-1392)] (by decide) intcert00
  have S:(fun j:Fin 4=>( (![(-1),(-1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(34531),(-384),(672),(-1392)]:Fin 4 → ℤ) j:ℚ)/((29:ℤ):ℚ))=(![(34531/29),(-384/29),(672/29),(-48)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((232:ℤ):ℚ)/((29:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom00:(∑j,(![(34531/29),(-384/29),(672/29),(-48)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert01:intCert 20 roots ![(-1),(-1),(-1),(1)] 29 (232) ![(40291),(-1028),(668),(-1334)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert01:rationalCert 20 roots ![(-1),(-1),(-1),(1)] (8) ![(40291/29),(-1028/29),(668/29),(-46)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(-1),(1)] 29 (232) ![(40291),(-1028),(668),(-1334)] (by decide) intcert01
  have S:(fun j:Fin 4=>( (![(-1),(-1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(40291),(-1028),(668),(-1334)]:Fin 4 → ℤ) j:ℚ)/((29:ℤ):ℚ))=(![(40291/29),(-1028/29),(668/29),(-46)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((232:ℤ):ℚ)/((29:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom01:(∑j,(![(40291/29),(-1028/29),(668/29),(-46)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert02:intCert 20 roots ![(-1),(-1),(1),(-1)] 203 (1624) ![(150997),(7020),(4738),(-10556)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert02:rationalCert 20 roots ![(-1),(-1),(1),(-1)] (8) ![(21571/29),(7020/203),(4738/203),(-52)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(1),(-1)] 203 (1624) ![(150997),(7020),(4738),(-10556)] (by decide) intcert02
  have S:(fun j:Fin 4=>( (![(-1),(-1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(150997),(7020),(4738),(-10556)]:Fin 4 → ℤ) j:ℚ)/((203:ℤ):ℚ))=(![(21571/29),(7020/203),(4738/203),(-52)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1624:ℤ):ℚ)/((203:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom02:(∑j,(![(21571/29),(7020/203),(4738/203),(-52)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert03:intCert 20 roots ![(-1),(-1),(1),(1)] 203 (1624) ![(191317),(2512),(4710),(-10150)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert03:rationalCert 20 roots ![(-1),(-1),(1),(1)] (8) ![(27331/29),(2512/203),(4710/203),(-50)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(1),(1)] 203 (1624) ![(191317),(2512),(4710),(-10150)] (by decide) intcert03
  have S:(fun j:Fin 4=>( (![(-1),(-1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(191317),(2512),(4710),(-10150)]:Fin 4 → ℤ) j:ℚ)/((203:ℤ):ℚ))=(![(27331/29),(2512/203),(4710/203),(-50)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1624:ℤ):ℚ)/((203:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom03:(∑j,(![(27331/29),(2512/203),(4710/203),(-50)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert04:intCert 20 roots ![(-1),(1),(-1),(-1)] 29 (232) ![(41771),(-1125),(671),(-1334)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert04:rationalCert 20 roots ![(-1),(1),(-1),(-1)] (8) ![(41771/29),(-1125/29),(671/29),(-46)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(-1),(-1)] 29 (232) ![(41771),(-1125),(671),(-1334)] (by decide) intcert04
  have S:(fun j:Fin 4=>( (![(-1),(1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(41771),(-1125),(671),(-1334)]:Fin 4 → ℤ) j:ℚ)/((29:ℤ):ℚ))=(![(41771/29),(-1125/29),(671/29),(-46)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((232:ℤ):ℚ)/((29:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom04:(∑j,(![(41771/29),(-1125/29),(671/29),(-46)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert05:intCert 20 roots ![(-1),(1),(-1),(1)] 1 (8) ![(1639),(-61),(23),(-44)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert05:rationalCert 20 roots ![(-1),(1),(-1),(1)] (8) ![(1639),(-61),(23),(-44)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(-1),(1)] 1 (8) ![(1639),(-61),(23),(-44)] (by decide) intcert05
  have S:(fun j:Fin 4=>( (![(-1),(1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(1639),(-61),(23),(-44)]:Fin 4 → ℤ) j:ℚ)/((1:ℤ):ℚ))=(![(1639),(-61),(23),(-44)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((8:ℤ):ℚ)/((1:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom05:(∑j,(![(1639),(-61),(23),(-44)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert06:intCert 20 roots ![(-1),(1),(1),(-1)] 203 (1624) ![(201677),(1833),(4731),(-10150)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert06:rationalCert 20 roots ![(-1),(1),(1),(-1)] (8) ![(28811/29),(1833/203),(4731/203),(-50)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(1),(-1)] 203 (1624) ![(201677),(1833),(4731),(-10150)] (by decide) intcert06
  have S:(fun j:Fin 4=>( (![(-1),(1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(201677),(1833),(4731),(-10150)]:Fin 4 → ℤ) j:ℚ)/((203:ℤ):ℚ))=(![(28811/29),(1833/203),(4731/203),(-50)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1624:ℤ):ℚ)/((203:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom06:(∑j,(![(28811/29),(1833/203),(4731/203),(-50)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert07:intCert 20 roots ![(-1),(1),(1),(1)] 203 (1624) ![(241997),(-2675),(4703),(-9744)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert07:rationalCert 20 roots ![(-1),(1),(1),(1)] (8) ![(34571/29),(-2675/203),(4703/203),(-48)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(1),(1)] 203 (1624) ![(241997),(-2675),(4703),(-9744)] (by decide) intcert07
  have S:(fun j:Fin 4=>( (![(-1),(1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(241997),(-2675),(4703),(-9744)]:Fin 4 → ℤ) j:ℚ)/((203:ℤ):ℚ))=(![(34571/29),(-2675/203),(4703/203),(-48)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1624:ℤ):ℚ)/((203:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom07:(∑j,(![(34571/29),(-2675/203),(4703/203),(-48)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(-1),(1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert08:intCert 20 roots ![(1),(-1),(-1),(-1)] 203 (1624) ![(241843),(-2701),(4705),(-9744)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert08:rationalCert 20 roots ![(1),(-1),(-1),(-1)] (8) ![(34549/29),(-2701/203),(4705/203),(-48)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(-1),(-1)] 203 (1624) ![(241843),(-2701),(4705),(-9744)] (by decide) intcert08
  have S:(fun j:Fin 4=>( (![(1),(-1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(241843),(-2701),(4705),(-9744)]:Fin 4 → ℤ) j:ℚ)/((203:ℤ):ℚ))=(![(34549/29),(-2701/203),(4705/203),(-48)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1624:ℤ):ℚ)/((203:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom08:(∑j,(![(34549/29),(-2701/203),(4705/203),(-48)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert09:intCert 20 roots ![(1),(-1),(-1),(1)] 203 (1624) ![(282163),(-7209),(4677),(-9338)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert09:rationalCert 20 roots ![(1),(-1),(-1),(1)] (8) ![(40309/29),(-7209/203),(4677/203),(-46)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(-1),(1)] 203 (1624) ![(282163),(-7209),(4677),(-9338)] (by decide) intcert09
  have S:(fun j:Fin 4=>( (![(1),(-1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(282163),(-7209),(4677),(-9338)]:Fin 4 → ℤ) j:ℚ)/((203:ℤ):ℚ))=(![(40309/29),(-7209/203),(4677/203),(-46)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1624:ℤ):ℚ)/((203:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom09:(∑j,(![(40309/29),(-7209/203),(4677/203),(-46)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert10:intCert 20 roots ![(1),(-1),(1),(-1)] 29 (232) ![(21589),(1001),(677),(-1508)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert10:rationalCert 20 roots ![(1),(-1),(1),(-1)] (8) ![(21589/29),(1001/29),(677/29),(-52)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(1),(-1)] 29 (232) ![(21589),(1001),(677),(-1508)] (by decide) intcert10
  have S:(fun j:Fin 4=>( (![(1),(-1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(21589),(1001),(677),(-1508)]:Fin 4 → ℤ) j:ℚ)/((29:ℤ):ℚ))=(![(21589/29),(1001/29),(677/29),(-52)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((232:ℤ):ℚ)/((29:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom10:(∑j,(![(21589/29),(1001/29),(677/29),(-52)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert11:intCert 20 roots ![(1),(-1),(1),(1)] 29 (232) ![(27349),(357),(673),(-1450)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert11:rationalCert 20 roots ![(1),(-1),(1),(1)] (8) ![(27349/29),(357/29),(673/29),(-50)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(1),(1)] 29 (232) ![(27349),(357),(673),(-1450)] (by decide) intcert11
  have S:(fun j:Fin 4=>( (![(1),(-1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(27349),(357),(673),(-1450)]:Fin 4 → ℤ) j:ℚ)/((29:ℤ):ℚ))=(![(27349/29),(357/29),(673/29),(-50)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((232:ℤ):ℚ)/((29:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom11:(∑j,(![(27349/29),(357/29),(673/29),(-50)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert12:intCert 20 roots ![(1),(1),(-1),(-1)] 7 (56) ![(10087),(-272),(162),(-322)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert12:rationalCert 20 roots ![(1),(1),(-1),(-1)] (8) ![(1441),(-272/7),(162/7),(-46)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(-1),(-1)] 7 (56) ![(10087),(-272),(162),(-322)] (by decide) intcert12
  have S:(fun j:Fin 4=>( (![(1),(1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(10087),(-272),(162),(-322)]:Fin 4 → ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(1441),(-272/7),(162/7),(-46)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((56:ℤ):ℚ)/((7:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom12:(∑j,(![(1441),(-272/7),(162/7),(-46)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert13:intCert 20 roots ![(1),(1),(-1),(1)] 203 (1624) ![(332843),(-12396),(4670),(-8932)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert13:rationalCert 20 roots ![(1),(1),(-1),(1)] (8) ![(47549/29),(-12396/203),(4670/203),(-44)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(-1),(1)] 203 (1624) ![(332843),(-12396),(4670),(-8932)] (by decide) intcert13
  have S:(fun j:Fin 4=>( (![(1),(1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(332843),(-12396),(4670),(-8932)]:Fin 4 → ℤ) j:ℚ)/((203:ℤ):ℚ))=(![(47549/29),(-12396/203),(4670/203),(-44)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1624:ℤ):ℚ)/((203:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom13:(∑j,(![(47549/29),(-12396/203),(4670/203),(-44)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert14:intCert 20 roots ![(1),(1),(1),(-1)] 29 (232) ![(28829),(260),(676),(-1450)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert14:rationalCert 20 roots ![(1),(1),(1),(-1)] (8) ![(28829/29),(260/29),(676/29),(-50)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(1),(-1)] 29 (232) ![(28829),(260),(676),(-1450)] (by decide) intcert14
  have S:(fun j:Fin 4=>( (![(1),(1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(28829),(260),(676),(-1450)]:Fin 4 → ℤ) j:ℚ)/((29:ℤ):ℚ))=(![(28829/29),(260/29),(676/29),(-50)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((232:ℤ):ℚ)/((29:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom14:(∑j,(![(28829/29),(260/29),(676/29),(-50)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem intcert15:intCert 20 roots ![(1),(1),(1),(1)] 29 (232) ![(34589),(-384),(672),(-1392)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert15:rationalCert 20 roots ![(1),(1),(1),(1)] (8) ![(34589/29),(-384/29),(672/29),(-48)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(1),(1)] 29 (232) ![(34589),(-384),(672),(-1392)] (by decide) intcert15
  have S:(fun j:Fin 4=>( (![(1),(1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(34589),(-384),(672),(-1392)]:Fin 4 → ℤ) j:ℚ)/((29:ℤ):ℚ))=(![(34589/29),(-384/29),(672/29),(-48)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((232:ℤ):ℚ)/((29:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom15:(∑j,(![(34589/29),(-384/29),(672/29),(-48)]:Fin 4 → ℚ) j*momentQ 20 j)≤ (∑j,wQ j*(![(1),(1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(7520/29):=by decide +kernel
theorem certs (s:Fin 4 → Bool):∃k:ℚ,∃a:Fin 4 → ℚ,rationalCert 20 roots (signQ s) k a∧k≤ (8:ℚ)∧
    (∑j,a j*momentQ 20 j)≤ (∑j,wQ j*signQ s j)-k*(7520/29:ℚ):=by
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
    exact ⟨8,![(34531/29),(-384/29),(672/29),(-48)],cert00,by norm_num,mom00⟩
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
    exact ⟨8,![(40291/29),(-1028/29),(668/29),(-46)],cert01,by norm_num,mom01⟩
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
    exact ⟨8,![(21571/29),(7020/203),(4738/203),(-52)],cert02,by norm_num,mom02⟩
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
    exact ⟨8,![(27331/29),(2512/203),(4710/203),(-50)],cert03,by norm_num,mom03⟩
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
    exact ⟨8,![(41771/29),(-1125/29),(671/29),(-46)],cert04,by norm_num,mom04⟩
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
    exact ⟨8,![(1639),(-61),(23),(-44)],cert05,by norm_num,mom05⟩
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
    exact ⟨8,![(28811/29),(1833/203),(4731/203),(-50)],cert06,by norm_num,mom06⟩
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
    exact ⟨8,![(34571/29),(-2675/203),(4703/203),(-48)],cert07,by norm_num,mom07⟩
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
    exact ⟨8,![(34549/29),(-2701/203),(4705/203),(-48)],cert08,by norm_num,mom08⟩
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
    exact ⟨8,![(40309/29),(-7209/203),(4677/203),(-46)],cert09,by norm_num,mom09⟩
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
    exact ⟨8,![(21589/29),(1001/29),(677/29),(-52)],cert10,by norm_num,mom10⟩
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
    exact ⟨8,![(27349/29),(357/29),(673/29),(-50)],cert11,by norm_num,mom11⟩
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
    exact ⟨8,![(1441),(-272/7),(162/7),(-46)],cert12,by norm_num,mom12⟩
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
    exact ⟨8,![(47549/29),(-12396/203),(4670/203),(-44)],cert13,by norm_num,mom13⟩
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
    exact ⟨8,![(28829/29),(260/29),(676/29),(-50)],cert14,by norm_num,mom14⟩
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
    exact ⟨8,![(34589/29),(-384/29),(672/29),(-48)],cert15,by norm_num,mom15⟩
theorem minval:sharpMinValue 20=2/3+(7520/29:ℝ)/(20:ℝ)^3:=by norm_num [sharpMinValue]
theorem rigidity (q:Law (Ground 3 20))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 20↔gridProb q=massN c (fun i=>(wQ i:ℝ)):=by
  rw [w_eq]
  exact MathProofs.CorrelationGapBlockMinimumGrid.R2.residue_rigidity 6 (by decide) q hq
theorem upper (q:Law (Ground 3 20))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤ (32000:ℝ)*(expect q coverage-sharpMinValue 20):=by
  have E:=unique_finite_tv_upper (by decide:0 < 20) c c_inj roots root_eq wQ (7520/29:ℚ) (8:ℚ) (by norm_num [minval]) certs q hq
  norm_num at E
  exact E
def witnessRoots:Fin 5 → Triple:=![(0,20,20),(6,6,6),(6,6,7),(6,7,7),(7,7,7)]
def witnessPoint (i:Fin 5):SortedGrid 20:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessQ:Fin 5 → ℚ:=![(19/609),(17/203),(99/203),(223/609),(19/609)]
def witnessWeight (i:Fin 5):ℝ:=(witnessQ i:ℝ)
def witnessSign:Fin 4 → Bool:=![(false),(false),(true),(false)]
theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=(157939/609:ℝ):=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_reward (j:Fin 5):signReward c witnessSign (witnessPoint j)=(rewardQ roots (signQ witnessSign) (witnessRoots j):ℝ):=by
  rw [←show toTriple (witnessPoint j)=witnessRoots j by simp [witnessPoint,toTriple_tripleToGrid],rewardQ_cast c c_inj roots root_eq]
  simp_rw [signQ_cast,rewardR_sign]
theorem witness_score:(∑x,massN witnessPoint witnessWeight x*signReward c witnessSign x)=(23/609:ℝ):=by
  rw [massN_weighted_sum]
  simp_rw [witness_reward,witnessWeight]
  have E:(∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i))=(23/609:ℚ):=by decide +kernel
  have F:((∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i):ℚ):ℝ)=(23/609:ℝ):=by rw [E];norm_num
  push_cast at F
  exact F
theorem baseline_score:(∑j,(wQ j:ℝ)*signReal (witnessSign j))=(-43/203:ℝ):=by
  have E:(∑j,wQ j*signQ witnessSign j)=(-43/203:ℚ):=by decide +kernel
  have F:((∑j,wQ j*signQ witnessSign j:ℚ):ℝ)=(-43/203:ℝ):=by rw [E];norm_num
  push_cast at F
  simpa only [signQ_cast] using F

theorem sharp:
    ∃q:Law (Ground 3 20),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 20=(19/4872000:ℝ)∧
      tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))=(32000:ℝ)*(expect q coverage-sharpMinValue 20):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight,witnessQ]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 20) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 20) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 20=(19/4872000:ℝ):=by rw [minval];norm_num at P ⊢;linarith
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
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV20
