import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
import MathProofs.CorrelationGapBlockMinimumIntCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV17
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def roots:Fin 4 → Triple:=MathProofs.CorrelationGapBlockMinimumGrid.R2.roots 5
def c : Fin 4 → SortedGrid 17:=MathProofs.CorrelationGapBlockMinimumGrid.R2.point 5 (by decide)
def wQ:Fin 4 → ℚ:=![(16/441),(17/147),(170/441),(68/147)]
theorem c_inj:Function.Injective c:=by unfold c;exact MathProofs.CorrelationGapBlockMinimumGrid.R2.point_inj 5 (by decide)
theorem root_eq (i:Fin 4):toTriple (c i)=roots i:=by simp [c,roots,MathProofs.CorrelationGapBlockMinimumGrid.R2.point,toTriple_tripleToGrid]
theorem w_eq:(fun i=>(wQ i:ℝ))=MathProofs.CorrelationGapBlockMinimumGrid.R2.weight 5:=by funext i;fin_cases i <;> norm_num [wQ,MathProofs.CorrelationGapBlockMinimumGrid.R2.weight,MathProofs.CorrelationGapBlockMinimumGrid.R2.massnum,MathProofs.CorrelationGapBlockMinimumGrid.R2.massden] <;> ring
theorem intcert00:intCert 17 roots ![(-1),(-1),(-1),(-1)] 49 (392) ![(37351),(-760),(960),(-1960)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert00:rationalCert 17 roots ![(-1),(-1),(-1),(-1)] (8) ![(37351/49),(-760/49),(960/49),(-40)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(-1),(-1)] 49 (392) ![(37351),(-760),(960),(-1960)] (by decide) intcert00
  have S:(fun j:Fin 4=>( (![(-1),(-1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(37351),(-760),(960),(-1960)]:Fin 4 → ℤ) j:ℚ)/((49:ℤ):ℚ))=(![(37351/49),(-760/49),(960/49),(-40)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((392:ℤ):ℚ)/((49:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom00:(∑j,(![(37351/49),(-760/49),(960/49),(-40)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert01:intCert 17 roots ![(-1),(-1),(-1),(1)] 7 (56) ![(6283),(-236),(136),(-266)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert01:rationalCert 17 roots ![(-1),(-1),(-1),(1)] (8) ![(6283/7),(-236/7),(136/7),(-38)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(-1),(1)] 7 (56) ![(6283),(-236),(136),(-266)] (by decide) intcert01
  have S:(fun j:Fin 4=>( (![(-1),(-1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(6283),(-236),(136),(-266)]:Fin 4 → ℤ) j:ℚ)/((7:ℤ):ℚ))=(![(6283/7),(-236/7),(136/7),(-38)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((56:ℤ):ℚ)/((7:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom01:(∑j,(![(6283/7),(-236/7),(136/7),(-38)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert02:intCert 17 roots ![(-1),(-1),(1),(-1)] 147 (1176) ![(66153),(3575),(2909),(-6468)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert02:rationalCert 17 roots ![(-1),(-1),(1),(-1)] (8) ![(22051/49),(3575/147),(2909/147),(-44)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(1),(-1)] 147 (1176) ![(66153),(3575),(2909),(-6468)] (by decide) intcert02
  have S:(fun j:Fin 4=>( (![(-1),(-1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(66153),(3575),(2909),(-6468)]:Fin 4 → ℤ) j:ℚ)/((147:ℤ):ℚ))=(![(22051/49),(3575/147),(2909/147),(-44)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1176:ℤ):ℚ)/((147:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom02:(∑j,(![(22051/49),(3575/147),(2909/147),(-44)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert03:intCert 17 roots ![(-1),(-1),(1),(1)] 147 (1176) ![(86043),(899),(2885),(-6174)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert03:rationalCert 17 roots ![(-1),(-1),(1),(1)] (8) ![(28681/49),(899/147),(2885/147),(-42)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(1),(1)] 147 (1176) ![(86043),(899),(2885),(-6174)] (by decide) intcert03
  have S:(fun j:Fin 4=>( (![(-1),(-1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(86043),(899),(2885),(-6174)]:Fin 4 → ℤ) j:ℚ)/((147:ℤ):ℚ))=(![(28681/49),(899/147),(2885/147),(-42)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1176:ℤ):ℚ)/((147:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom03:(∑j,(![(28681/49),(899/147),(2885/147),(-42)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert04:intCert 17 roots ![(-1),(1),(-1),(-1)] 49 (392) ![(46089),(-1816),(958),(-1862)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert04:rationalCert 17 roots ![(-1),(1),(-1),(-1)] (8) ![(46089/49),(-1816/49),(958/49),(-38)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(-1),(-1)] 49 (392) ![(46089),(-1816),(958),(-1862)] (by decide) intcert04
  have S:(fun j:Fin 4=>( (![(-1),(1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(46089),(-1816),(958),(-1862)]:Fin 4 → ℤ) j:ℚ)/((49:ℤ):ℚ))=(![(46089/49),(-1816/49),(958/49),(-38)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((392:ℤ):ℚ)/((49:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom04:(∑j,(![(46089/49),(-1816/49),(958/49),(-38)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert05:intCert 17 roots ![(-1),(1),(-1),(1)] 49 (392) ![(52719),(-2708),(950),(-1764)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert05:rationalCert 17 roots ![(-1),(1),(-1),(1)] (8) ![(52719/49),(-2708/49),(950/49),(-36)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(-1),(1)] 49 (392) ![(52719),(-2708),(950),(-1764)] (by decide) intcert05
  have S:(fun j:Fin 4=>( (![(-1),(1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(52719),(-2708),(950),(-1764)]:Fin 4 → ℤ) j:ℚ)/((49:ℤ):ℚ))=(![(52719/49),(-2708/49),(950/49),(-36)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((392:ℤ):ℚ)/((49:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom05:(∑j,(![(52719/49),(-2708/49),(950/49),(-36)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert06:intCert 17 roots ![(-1),(1),(1),(-1)] 147 (1176) ![(92367),(407),(2903),(-6174)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert06:rationalCert 17 roots ![(-1),(1),(1),(-1)] (8) ![(30789/49),(407/147),(2903/147),(-42)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(1),(-1)] 147 (1176) ![(92367),(407),(2903),(-6174)] (by decide) intcert06
  have S:(fun j:Fin 4=>( (![(-1),(1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(92367),(407),(2903),(-6174)]:Fin 4 → ℤ) j:ℚ)/((147:ℤ):ℚ))=(![(30789/49),(407/147),(2903/147),(-42)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1176:ℤ):ℚ)/((147:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom06:(∑j,(![(30789/49),(407/147),(2903/147),(-42)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert07:intCert 17 roots ![(-1),(1),(1),(1)] 147 (1176) ![(112257),(-2269),(2879),(-5880)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert07:rationalCert 17 roots ![(-1),(1),(1),(1)] (8) ![(37419/49),(-2269/147),(2879/147),(-40)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(1),(1)] 147 (1176) ![(112257),(-2269),(2879),(-5880)] (by decide) intcert07
  have S:(fun j:Fin 4=>( (![(-1),(1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(112257),(-2269),(2879),(-5880)]:Fin 4 → ℤ) j:ℚ)/((147:ℤ):ℚ))=(![(37419/49),(-2269/147),(2879/147),(-40)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1176:ℤ):ℚ)/((147:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom07:(∑j,(![(37419/49),(-2269/147),(2879/147),(-40)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(-1),(1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert08:intCert 17 roots ![(1),(-1),(-1),(-1)] 147 (1176) ![(112143),(-2291),(2881),(-5880)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert08:rationalCert 17 roots ![(1),(-1),(-1),(-1)] (8) ![(37381/49),(-2291/147),(2881/147),(-40)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(-1),(-1)] 147 (1176) ![(112143),(-2291),(2881),(-5880)] (by decide) intcert08
  have S:(fun j:Fin 4=>( (![(1),(-1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(112143),(-2291),(2881),(-5880)]:Fin 4 → ℤ) j:ℚ)/((147:ℤ):ℚ))=(![(37381/49),(-2291/147),(2881/147),(-40)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1176:ℤ):ℚ)/((147:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom08:(∑j,(![(37381/49),(-2291/147),(2881/147),(-40)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert09:intCert 17 roots ![(1),(-1),(-1),(1)] 147 (1176) ![(132033),(-4967),(2857),(-5586)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert09:rationalCert 17 roots ![(1),(-1),(-1),(1)] (8) ![(44011/49),(-4967/147),(2857/147),(-38)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(-1),(1)] 147 (1176) ![(132033),(-4967),(2857),(-5586)] (by decide) intcert09
  have S:(fun j:Fin 4=>( (![(1),(-1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(132033),(-4967),(2857),(-5586)]:Fin 4 → ℤ) j:ℚ)/((147:ℤ):ℚ))=(![(44011/49),(-4967/147),(2857/147),(-38)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1176:ℤ):ℚ)/((147:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom09:(∑j,(![(44011/49),(-4967/147),(2857/147),(-38)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert10:intCert 17 roots ![(1),(-1),(1),(-1)] 49 (392) ![(22081),(1188),(970),(-2156)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert10:rationalCert 17 roots ![(1),(-1),(1),(-1)] (8) ![(22081/49),(1188/49),(970/49),(-44)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(1),(-1)] 49 (392) ![(22081),(1188),(970),(-2156)] (by decide) intcert10
  have S:(fun j:Fin 4=>( (![(1),(-1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(22081),(1188),(970),(-2156)]:Fin 4 → ℤ) j:ℚ)/((49:ℤ):ℚ))=(![(22081/49),(1188/49),(970/49),(-44)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((392:ℤ):ℚ)/((49:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom10:(∑j,(![(22081/49),(1188/49),(970/49),(-44)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert11:intCert 17 roots ![(1),(-1),(1),(1)] 49 (392) ![(28711),(296),(962),(-2058)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert11:rationalCert 17 roots ![(1),(-1),(1),(1)] (8) ![(28711/49),(296/49),(962/49),(-42)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(1),(1)] 49 (392) ![(28711),(296),(962),(-2058)] (by decide) intcert11
  have S:(fun j:Fin 4=>( (![(1),(-1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(28711),(296),(962),(-2058)]:Fin 4 → ℤ) j:ℚ)/((49:ℤ):ℚ))=(![(28711/49),(296/49),(962/49),(-42)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((392:ℤ):ℚ)/((49:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom11:(∑j,(![(28711/49),(296/49),(962/49),(-42)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert12:intCert 17 roots ![(1),(1),(-1),(-1)] 147 (1176) ![(138357),(-5459),(2875),(-5586)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert12:rationalCert 17 roots ![(1),(1),(-1),(-1)] (8) ![(46119/49),(-5459/147),(2875/147),(-38)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(-1),(-1)] 147 (1176) ![(138357),(-5459),(2875),(-5586)] (by decide) intcert12
  have S:(fun j:Fin 4=>( (![(1),(1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(138357),(-5459),(2875),(-5586)]:Fin 4 → ℤ) j:ℚ)/((147:ℤ):ℚ))=(![(46119/49),(-5459/147),(2875/147),(-38)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1176:ℤ):ℚ)/((147:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom12:(∑j,(![(46119/49),(-5459/147),(2875/147),(-38)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert13:intCert 17 roots ![(1),(1),(-1),(1)] 147 (1176) ![(158247),(-8135),(2851),(-5292)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert13:rationalCert 17 roots ![(1),(1),(-1),(1)] (8) ![(52749/49),(-8135/147),(2851/147),(-36)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(-1),(1)] 147 (1176) ![(158247),(-8135),(2851),(-5292)] (by decide) intcert13
  have S:(fun j:Fin 4=>( (![(1),(1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(158247),(-8135),(2851),(-5292)]:Fin 4 → ℤ) j:ℚ)/((147:ℤ):ℚ))=(![(52749/49),(-8135/147),(2851/147),(-36)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((1176:ℤ):ℚ)/((147:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom13:(∑j,(![(52749/49),(-8135/147),(2851/147),(-36)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert14:intCert 17 roots ![(1),(1),(1),(-1)] 49 (392) ![(30819),(132),(968),(-2058)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert14:rationalCert 17 roots ![(1),(1),(1),(-1)] (8) ![(30819/49),(132/49),(968/49),(-42)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(1),(-1)] 49 (392) ![(30819),(132),(968),(-2058)] (by decide) intcert14
  have S:(fun j:Fin 4=>( (![(1),(1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(30819),(132),(968),(-2058)]:Fin 4 → ℤ) j:ℚ)/((49:ℤ):ℚ))=(![(30819/49),(132/49),(968/49),(-42)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((392:ℤ):ℚ)/((49:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom14:(∑j,(![(30819/49),(132/49),(968/49),(-42)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem intcert15:intCert 17 roots ![(1),(1),(1),(1)] 49 (392) ![(37449),(-760),(960),(-1960)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert15:rationalCert 17 roots ![(1),(1),(1),(1)] (8) ![(37449/49),(-760/49),(960/49),(-40)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(1),(1)] 49 (392) ![(37449),(-760),(960),(-1960)] (by decide) intcert15
  have S:(fun j:Fin 4=>( (![(1),(1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(37449),(-760),(960),(-1960)]:Fin 4 → ℤ) j:ℚ)/((49:ℤ):ℚ))=(![(37449/49),(-760/49),(960/49),(-40)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((392:ℤ):ℚ)/((49:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom15:(∑j,(![(37449/49),(-760/49),(960/49),(-40)]:Fin 4 → ℚ) j*momentQ 17 j)≤ (∑j,wQ j*(![(1),(1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(22865/147):=by decide +kernel
theorem certs (s:Fin 4 → Bool):∃k:ℚ,∃a:Fin 4 → ℚ,rationalCert 17 roots (signQ s) k a∧k≤ (8:ℚ)∧
    (∑j,a j*momentQ 17 j)≤ (∑j,wQ j*signQ s j)-k*(22865/147:ℚ):=by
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
    exact ⟨8,![(37351/49),(-760/49),(960/49),(-40)],cert00,by norm_num,mom00⟩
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
    exact ⟨8,![(6283/7),(-236/7),(136/7),(-38)],cert01,by norm_num,mom01⟩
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
    exact ⟨8,![(22051/49),(3575/147),(2909/147),(-44)],cert02,by norm_num,mom02⟩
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
    exact ⟨8,![(28681/49),(899/147),(2885/147),(-42)],cert03,by norm_num,mom03⟩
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
    exact ⟨8,![(46089/49),(-1816/49),(958/49),(-38)],cert04,by norm_num,mom04⟩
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
    exact ⟨8,![(52719/49),(-2708/49),(950/49),(-36)],cert05,by norm_num,mom05⟩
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
    exact ⟨8,![(30789/49),(407/147),(2903/147),(-42)],cert06,by norm_num,mom06⟩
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
    exact ⟨8,![(37419/49),(-2269/147),(2879/147),(-40)],cert07,by norm_num,mom07⟩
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
    exact ⟨8,![(37381/49),(-2291/147),(2881/147),(-40)],cert08,by norm_num,mom08⟩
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
    exact ⟨8,![(44011/49),(-4967/147),(2857/147),(-38)],cert09,by norm_num,mom09⟩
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
    exact ⟨8,![(22081/49),(1188/49),(970/49),(-44)],cert10,by norm_num,mom10⟩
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
    exact ⟨8,![(28711/49),(296/49),(962/49),(-42)],cert11,by norm_num,mom11⟩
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
    exact ⟨8,![(46119/49),(-5459/147),(2875/147),(-38)],cert12,by norm_num,mom12⟩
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
    exact ⟨8,![(52749/49),(-8135/147),(2851/147),(-36)],cert13,by norm_num,mom13⟩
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
    exact ⟨8,![(30819/49),(132/49),(968/49),(-42)],cert14,by norm_num,mom14⟩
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
    exact ⟨8,![(37449/49),(-760/49),(960/49),(-40)],cert15,by norm_num,mom15⟩
theorem minval:sharpMinValue 17=2/3+(22865/147:ℝ)/(17:ℝ)^3:=by norm_num [sharpMinValue]
theorem rigidity (q:Law (Ground 3 17))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 17↔gridProb q=massN c (fun i=>(wQ i:ℝ)):=by
  rw [w_eq]
  exact MathProofs.CorrelationGapBlockMinimumGrid.R2.residue_rigidity 5 (by decide) q hq
theorem upper (q:Law (Ground 3 17))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤ (19652:ℝ)*(expect q coverage-sharpMinValue 17):=by
  have E:=unique_finite_tv_upper (by decide:0 < 17) c c_inj roots root_eq wQ (22865/147:ℚ) (8:ℚ) (by norm_num [minval]) certs q hq
  norm_num at E
  exact E
def witnessRoots:Fin 5 → Triple:=![(0,17,17),(5,5,5),(5,5,6),(5,6,6),(6,6,6)]
def witnessPoint (i:Fin 5):SortedGrid 17:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessQ:Fin 5 → ℚ:=![(16/441),(5/63),(218/441),(52/147),(16/441)]
def witnessWeight (i:Fin 5):ℝ:=(witnessQ i:ℝ)
def witnessSign:Fin 4 → Bool:=![(false),(false),(true),(false)]
theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=(68611/441:ℝ):=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_reward (j:Fin 5):signReward c witnessSign (witnessPoint j)=(rewardQ roots (signQ witnessSign) (witnessRoots j):ℝ):=by
  rw [←show toTriple (witnessPoint j)=witnessRoots j by simp [witnessPoint,toTriple_tripleToGrid],rewardQ_cast c c_inj roots root_eq]
  simp_rw [signQ_cast,rewardR_sign]
theorem witness_score:(∑x,massN witnessPoint witnessWeight x*signReward c witnessSign x)=(3/49:ℝ):=by
  rw [massN_weighted_sum]
  simp_rw [witness_reward,witnessWeight]
  have E:(∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i))=(3/49:ℚ):=by decide +kernel
  have F:((∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i):ℚ):ℝ)=(3/49:ℝ):=by rw [E];norm_num
  push_cast at F
  exact F
theorem baseline_score:(∑j,(wQ j:ℝ)*signReal (witnessSign j))=(-101/441:ℝ):=by
  have E:(∑j,wQ j*signQ witnessSign j)=(-101/441:ℚ):=by decide +kernel
  have F:((∑j,wQ j*signQ witnessSign j:ℚ):ℝ)=(-101/441:ℝ):=by rw [E];norm_num
  push_cast at F
  simpa only [signQ_cast] using F

theorem sharp:
    ∃q:Law (Ground 3 17),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 17=(16/2166633:ℝ)∧
      tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))=(19652:ℝ)*(expect q coverage-sharpMinValue 17):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight,witnessQ]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 17) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 17) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 17=(16/2166633:ℝ):=by rw [minval];norm_num at P ⊢;linarith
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
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV17
