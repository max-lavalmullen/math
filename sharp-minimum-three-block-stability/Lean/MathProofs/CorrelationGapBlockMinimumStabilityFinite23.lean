import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
import MathProofs.CorrelationGapBlockMinimumIntCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV23
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def roots:Fin 4 → Triple:=MathProofs.CorrelationGapBlockMinimumGrid.R2.roots 7
def c : Fin 4 → SortedGrid 23:=MathProofs.CorrelationGapBlockMinimumGrid.R2.point 7 (by decide)
def wQ:Fin 4 → ℚ:=![(11/402),(23/201),(161/402),(92/201)]
theorem c_inj:Function.Injective c:=by unfold c;exact MathProofs.CorrelationGapBlockMinimumGrid.R2.point_inj 7 (by decide)
theorem root_eq (i:Fin 4):toTriple (c i)=roots i:=by simp [c,roots,MathProofs.CorrelationGapBlockMinimumGrid.R2.point,toTriple_tripleToGrid]
theorem w_eq:(fun i=>(wQ i:ℝ))=MathProofs.CorrelationGapBlockMinimumGrid.R2.weight 7:=by funext i;fin_cases i <;> norm_num [wQ,MathProofs.CorrelationGapBlockMinimumGrid.R2.weight,MathProofs.CorrelationGapBlockMinimumGrid.R2.massnum,MathProofs.CorrelationGapBlockMinimumGrid.R2.massden] <;> ring
theorem intcert00:intCert 23 roots ![(-1),(-1),(-1),(-1)] 67 (536) ![(117141),(-616),(1792),(-3752)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert00:rationalCert 23 roots ![(-1),(-1),(-1),(-1)] (8) ![(117141/67),(-616/67),(1792/67),(-56)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(-1),(-1)] 67 (536) ![(117141),(-616),(1792),(-3752)] (by decide) intcert00
  have S:(fun j:Fin 4=>( (![(-1),(-1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(117141),(-616),(1792),(-3752)]:Fin 4 → ℤ) j:ℚ)/((67:ℤ):ℚ))=(![(117141/67),(-616/67),(1792/67),(-56)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((536:ℤ):ℚ)/((67:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom00:(∑j,(![(117141/67),(-616/67),(1792/67),(-56)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert01:intCert 23 roots ![(-1),(-1),(-1),(1)] 67 (536) ![(135495),(-2372),(1784),(-3618)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert01:rationalCert 23 roots ![(-1),(-1),(-1),(1)] (8) ![(135495/67),(-2372/67),(1784/67),(-54)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(-1),(1)] 67 (536) ![(135495),(-2372),(1784),(-3618)] (by decide) intcert01
  have S:(fun j:Fin 4=>( (![(-1),(-1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(135495),(-2372),(1784),(-3618)]:Fin 4 → ℤ) j:ℚ)/((67:ℤ):ℚ))=(![(135495/67),(-2372/67),(1784/67),(-54)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((536:ℤ):ℚ)/((67:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom01:(∑j,(![(135495/67),(-2372/67),(1784/67),(-54)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert02:intCert 23 roots ![(-1),(-1),(1),(-1)] 268 (2144) ![(306276),(12495),(7207),(-16080)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert02:rationalCert 23 roots ![(-1),(-1),(1),(-1)] (8) ![(76569/67),(12495/268),(7207/268),(-60)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(1),(-1)] 268 (2144) ![(306276),(12495),(7207),(-16080)] (by decide) intcert02
  have S:(fun j:Fin 4=>( (![(-1),(-1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(306276),(12495),(7207),(-16080)]:Fin 4 → ℤ) j:ℚ)/((268:ℤ):ℚ))=(![(76569/67),(12495/268),(7207/268),(-60)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2144:ℤ):ℚ)/((268:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom02:(∑j,(![(76569/67),(12495/268),(7207/268),(-60)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert03:intCert 23 roots ![(-1),(-1),(1),(1)] 268 (2144) ![(379692),(5471),(7175),(-15544)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert03:rationalCert 23 roots ![(-1),(-1),(1),(1)] (8) ![(94923/67),(5471/268),(7175/268),(-58)]:=by
  have H:=intCert_to_rat roots ![(-1),(-1),(1),(1)] 268 (2144) ![(379692),(5471),(7175),(-15544)] (by decide) intcert03
  have S:(fun j:Fin 4=>( (![(-1),(-1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(379692),(5471),(7175),(-15544)]:Fin 4 → ℤ) j:ℚ)/((268:ℤ):ℚ))=(![(94923/67),(5471/268),(7175/268),(-58)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2144:ℤ):ℚ)/((268:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom03:(∑j,(![(94923/67),(5471/268),(7175/268),(-58)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert04:intCert 23 roots ![(-1),(1),(-1),(-1)] 67 (536) ![(139451),(-2596),(1790),(-3618)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert04:rationalCert 23 roots ![(-1),(1),(-1),(-1)] (8) ![(139451/67),(-2596/67),(1790/67),(-54)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(-1),(-1)] 67 (536) ![(139451),(-2596),(1790),(-3618)] (by decide) intcert04
  have S:(fun j:Fin 4=>( (![(-1),(1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(139451),(-2596),(1790),(-3618)]:Fin 4 → ℤ) j:ℚ)/((67:ℤ):ℚ))=(![(139451/67),(-2596/67),(1790/67),(-54)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((536:ℤ):ℚ)/((67:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom04:(∑j,(![(139451/67),(-2596/67),(1790/67),(-54)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert05:intCert 23 roots ![(-1),(1),(-1),(1)] 67 (536) ![(157805),(-4352),(1782),(-3484)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert05:rationalCert 23 roots ![(-1),(1),(-1),(1)] (8) ![(157805/67),(-4352/67),(1782/67),(-52)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(-1),(1)] 67 (536) ![(157805),(-4352),(1782),(-3484)] (by decide) intcert05
  have S:(fun j:Fin 4=>( (![(-1),(1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(157805),(-4352),(1782),(-3484)]:Fin 4 → ℤ) j:ℚ)/((67:ℤ):ℚ))=(![(157805/67),(-4352/67),(1782/67),(-52)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((536:ℤ):ℚ)/((67:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom05:(∑j,(![(157805/67),(-4352/67),(1782/67),(-52)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert06:intCert 23 roots ![(-1),(1),(1),(-1)] 268 (2144) ![(395516),(4575),(7199),(-15544)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert06:rationalCert 23 roots ![(-1),(1),(1),(-1)] (8) ![(98879/67),(4575/268),(7199/268),(-58)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(1),(-1)] 268 (2144) ![(395516),(4575),(7199),(-15544)] (by decide) intcert06
  have S:(fun j:Fin 4=>( (![(-1),(1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(395516),(4575),(7199),(-15544)]:Fin 4 → ℤ) j:ℚ)/((268:ℤ):ℚ))=(![(98879/67),(4575/268),(7199/268),(-58)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2144:ℤ):ℚ)/((268:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom06:(∑j,(![(98879/67),(4575/268),(7199/268),(-58)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert07:intCert 23 roots ![(-1),(1),(1),(1)] 268 (2144) ![(468932),(-2449),(7167),(-15008)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert07:rationalCert 23 roots ![(-1),(1),(1),(1)] (8) ![(117233/67),(-2449/268),(7167/268),(-56)]:=by
  have H:=intCert_to_rat roots ![(-1),(1),(1),(1)] 268 (2144) ![(468932),(-2449),(7167),(-15008)] (by decide) intcert07
  have S:(fun j:Fin 4=>( (![(-1),(1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(-1),(1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(468932),(-2449),(7167),(-15008)]:Fin 4 → ℤ) j:ℚ)/((268:ℤ):ℚ))=(![(117233/67),(-2449/268),(7167/268),(-56)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2144:ℤ):ℚ)/((268:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom07:(∑j,(![(117233/67),(-2449/268),(7167/268),(-56)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(-1),(1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert08:intCert 23 roots ![(1),(-1),(-1),(-1)] 4 (32) ![(6996),(-37),(107),(-224)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert08:rationalCert 23 roots ![(1),(-1),(-1),(-1)] (8) ![(1749),(-37/4),(107/4),(-56)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(-1),(-1)] 4 (32) ![(6996),(-37),(107),(-224)] (by decide) intcert08
  have S:(fun j:Fin 4=>( (![(1),(-1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(6996),(-37),(107),(-224)]:Fin 4 → ℤ) j:ℚ)/((4:ℤ):ℚ))=(![(1749),(-37/4),(107/4),(-56)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((32:ℤ):ℚ)/((4:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom08:(∑j,(![(1749),(-37/4),(107/4),(-56)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert09:intCert 23 roots ![(1),(-1),(-1),(1)] 268 (2144) ![(542148),(-9503),(7137),(-14472)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert09:rationalCert 23 roots ![(1),(-1),(-1),(1)] (8) ![(135537/67),(-9503/268),(7137/268),(-54)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(-1),(1)] 268 (2144) ![(542148),(-9503),(7137),(-14472)] (by decide) intcert09
  have S:(fun j:Fin 4=>( (![(1),(-1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(542148),(-9503),(7137),(-14472)]:Fin 4 → ℤ) j:ℚ)/((268:ℤ):ℚ))=(![(135537/67),(-9503/268),(7137/268),(-54)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2144:ℤ):ℚ)/((268:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom09:(∑j,(![(135537/67),(-9503/268),(7137/268),(-54)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert10:intCert 23 roots ![(1),(-1),(1),(-1)] 67 (536) ![(76611),(3120),(1802),(-4020)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert10:rationalCert 23 roots ![(1),(-1),(1),(-1)] (8) ![(76611/67),(3120/67),(1802/67),(-60)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(1),(-1)] 67 (536) ![(76611),(3120),(1802),(-4020)] (by decide) intcert10
  have S:(fun j:Fin 4=>( (![(1),(-1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(76611),(3120),(1802),(-4020)]:Fin 4 → ℤ) j:ℚ)/((67:ℤ):ℚ))=(![(76611/67),(3120/67),(1802/67),(-60)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((536:ℤ):ℚ)/((67:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom10:(∑j,(![(76611/67),(3120/67),(1802/67),(-60)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert11:intCert 23 roots ![(1),(-1),(1),(1)] 67 (536) ![(94965),(1364),(1794),(-3886)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert11:rationalCert 23 roots ![(1),(-1),(1),(1)] (8) ![(94965/67),(1364/67),(1794/67),(-58)]:=by
  have H:=intCert_to_rat roots ![(1),(-1),(1),(1)] 67 (536) ![(94965),(1364),(1794),(-3886)] (by decide) intcert11
  have S:(fun j:Fin 4=>( (![(1),(-1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(-1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(94965),(1364),(1794),(-3886)]:Fin 4 → ℤ) j:ℚ)/((67:ℤ):ℚ))=(![(94965/67),(1364/67),(1794/67),(-58)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((536:ℤ):ℚ)/((67:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom11:(∑j,(![(94965/67),(1364/67),(1794/67),(-58)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert12:intCert 23 roots ![(1),(1),(-1),(-1)] 268 (2144) ![(557972),(-10399),(7161),(-14472)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert12:rationalCert 23 roots ![(1),(1),(-1),(-1)] (8) ![(139493/67),(-10399/268),(7161/268),(-54)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(-1),(-1)] 268 (2144) ![(557972),(-10399),(7161),(-14472)] (by decide) intcert12
  have S:(fun j:Fin 4=>( (![(1),(1),(-1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(557972),(-10399),(7161),(-14472)]:Fin 4 → ℤ) j:ℚ)/((268:ℤ):ℚ))=(![(139493/67),(-10399/268),(7161/268),(-54)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2144:ℤ):ℚ)/((268:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom12:(∑j,(![(139493/67),(-10399/268),(7161/268),(-54)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert13:intCert 23 roots ![(1),(1),(-1),(1)] 268 (2144) ![(631388),(-17423),(7129),(-13936)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert13:rationalCert 23 roots ![(1),(1),(-1),(1)] (8) ![(157847/67),(-17423/268),(7129/268),(-52)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(-1),(1)] 268 (2144) ![(631388),(-17423),(7129),(-13936)] (by decide) intcert13
  have S:(fun j:Fin 4=>( (![(1),(1),(-1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(-1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(631388),(-17423),(7129),(-13936)]:Fin 4 → ℤ) j:ℚ)/((268:ℤ):ℚ))=(![(157847/67),(-17423/268),(7129/268),(-52)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((2144:ℤ):ℚ)/((268:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom13:(∑j,(![(157847/67),(-17423/268),(7129/268),(-52)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert14:intCert 23 roots ![(1),(1),(1),(-1)] 67 (536) ![(98921),(1140),(1800),(-3886)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert14:rationalCert 23 roots ![(1),(1),(1),(-1)] (8) ![(98921/67),(1140/67),(1800/67),(-58)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(1),(-1)] 67 (536) ![(98921),(1140),(1800),(-3886)] (by decide) intcert14
  have S:(fun j:Fin 4=>( (![(1),(1),(1),(-1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(1),(-1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(98921),(1140),(1800),(-3886)]:Fin 4 → ℤ) j:ℚ)/((67:ℤ):ℚ))=(![(98921/67),(1140/67),(1800/67),(-58)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((536:ℤ):ℚ)/((67:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom14:(∑j,(![(98921/67),(1140/67),(1800/67),(-58)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem intcert15:intCert 23 roots ![(1),(1),(1),(1)] 67 (536) ![(117275),(-616),(1792),(-3752)]:=by intro j; fin_cases j <;> decide +kernel
theorem cert15:rationalCert 23 roots ![(1),(1),(1),(1)] (8) ![(117275/67),(-616/67),(1792/67),(-56)]:=by
  have H:=intCert_to_rat roots ![(1),(1),(1),(1)] 67 (536) ![(117275),(-616),(1792),(-3752)] (by decide) intcert15
  have S:(fun j:Fin 4=>( (![(1),(1),(1),(1)]:Fin 4 → ℤ) j:ℚ))=(![(1),(1),(1),(1)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have A:(fun j:Fin 4=>( (![(117275),(-616),(1792),(-3752)]:Fin 4 → ℤ) j:ℚ)/((67:ℤ):ℚ))=(![(117275/67),(-616/67),(1792/67),(-56)]:Fin 4 → ℚ):=by funext j;fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have K:((536:ℤ):ℚ)/((67:ℤ):ℚ)=(8:ℚ):=by norm_num
  rw [S,A,K] at H
  exact H
theorem mom15:(∑j,(![(117275/67),(-616/67),(1792/67),(-56)]:Fin 4 → ℚ) j*momentQ 23 j)≤ (∑j,wQ j*(![(1),(1),(1),(1)]:Fin 4 → ℚ) j)-(8)*(26887/67):=by decide +kernel
theorem certs (s:Fin 4 → Bool):∃k:ℚ,∃a:Fin 4 → ℚ,rationalCert 23 roots (signQ s) k a∧k≤ (8:ℚ)∧
    (∑j,a j*momentQ 23 j)≤ (∑j,wQ j*signQ s j)-k*(26887/67:ℚ):=by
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
    exact ⟨8,![(117141/67),(-616/67),(1792/67),(-56)],cert00,by norm_num,mom00⟩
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
    exact ⟨8,![(135495/67),(-2372/67),(1784/67),(-54)],cert01,by norm_num,mom01⟩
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
    exact ⟨8,![(76569/67),(12495/268),(7207/268),(-60)],cert02,by norm_num,mom02⟩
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
    exact ⟨8,![(94923/67),(5471/268),(7175/268),(-58)],cert03,by norm_num,mom03⟩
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
    exact ⟨8,![(139451/67),(-2596/67),(1790/67),(-54)],cert04,by norm_num,mom04⟩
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
    exact ⟨8,![(157805/67),(-4352/67),(1782/67),(-52)],cert05,by norm_num,mom05⟩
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
    exact ⟨8,![(98879/67),(4575/268),(7199/268),(-58)],cert06,by norm_num,mom06⟩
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
    exact ⟨8,![(117233/67),(-2449/268),(7167/268),(-56)],cert07,by norm_num,mom07⟩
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
    exact ⟨8,![(1749),(-37/4),(107/4),(-56)],cert08,by norm_num,mom08⟩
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
    exact ⟨8,![(135537/67),(-9503/268),(7137/268),(-54)],cert09,by norm_num,mom09⟩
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
    exact ⟨8,![(76611/67),(3120/67),(1802/67),(-60)],cert10,by norm_num,mom10⟩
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
    exact ⟨8,![(94965/67),(1364/67),(1794/67),(-58)],cert11,by norm_num,mom11⟩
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
    exact ⟨8,![(139493/67),(-10399/268),(7161/268),(-54)],cert12,by norm_num,mom12⟩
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
    exact ⟨8,![(157847/67),(-17423/268),(7129/268),(-52)],cert13,by norm_num,mom13⟩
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
    exact ⟨8,![(98921/67),(1140/67),(1800/67),(-58)],cert14,by norm_num,mom14⟩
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
    exact ⟨8,![(117275/67),(-616/67),(1792/67),(-56)],cert15,by norm_num,mom15⟩
theorem minval:sharpMinValue 23=2/3+(26887/67:ℝ)/(23:ℝ)^3:=by norm_num [sharpMinValue]
theorem rigidity (q:Law (Ground 3 23))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 23↔gridProb q=massN c (fun i=>(wQ i:ℝ)):=by
  rw [w_eq]
  exact MathProofs.CorrelationGapBlockMinimumGrid.R2.residue_rigidity 7 (by decide) q hq
theorem upper (q:Law (Ground 3 23))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤ (48668:ℝ)*(expect q coverage-sharpMinValue 23):=by
  have E:=unique_finite_tv_upper (by decide:0 < 23) c c_inj roots root_eq wQ (26887/67:ℚ) (8:ℚ) (by norm_num [minval]) certs q hq
  norm_num at E
  exact E
def witnessRoots:Fin 5 → Triple:=![(0,23,23),(7,7,7),(7,7,8),(7,8,8),(8,8,8)]
def witnessPoint (i:Fin 5):SortedGrid 23:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessQ:Fin 5 → ℚ:=![(11/402),(35/402),(97/201),(151/402),(11/402)]
def witnessWeight (i:Fin 5):ℝ:=(witnessQ i:ℝ)
def witnessSign:Fin 4 → Bool:=![(false),(false),(true),(false)]
theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=(161333/402:ℝ):=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_reward (j:Fin 5):signReward c witnessSign (witnessPoint j)=(rewardQ roots (signQ witnessSign) (witnessRoots j):ℝ):=by
  rw [←show toTriple (witnessPoint j)=witnessRoots j by simp [witnessPoint,toTriple_tripleToGrid],rewardQ_cast c c_inj roots root_eq]
  simp_rw [signQ_cast,rewardR_sign]
theorem witness_score:(∑x,massN witnessPoint witnessWeight x*signReward c witnessSign x)=(4/201:ℝ):=by
  rw [massN_weighted_sum]
  simp_rw [witness_reward,witnessWeight]
  have E:(∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i))=(4/201:ℚ):=by decide +kernel
  have F:((∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i):ℚ):ℝ)=(4/201:ℝ):=by rw [E];norm_num
  push_cast at F
  exact F
theorem baseline_score:(∑j,(wQ j:ℝ)*signReal (witnessSign j))=(-40/201:ℝ):=by
  have E:(∑j,wQ j*signQ witnessSign j)=(-40/201:ℚ):=by decide +kernel
  have F:((∑j,wQ j*signQ witnessSign j:ℚ):ℝ)=(-40/201:ℝ):=by rw [E];norm_num
  push_cast at F
  simpa only [signQ_cast] using F

theorem sharp:
    ∃q:Law (Ground 3 23),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 23=(11/4891134:ℝ)∧
      tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))=(48668:ℝ)*(expect q coverage-sharpMinValue 23):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight,witnessQ]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 23) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 23) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 23=(11/4891134:ℝ):=by rw [minval];norm_num at P ⊢;linarith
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
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV23
