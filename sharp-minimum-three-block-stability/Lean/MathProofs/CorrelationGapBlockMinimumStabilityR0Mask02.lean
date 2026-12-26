import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR0

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR0

namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Mask02

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 72*m^5 + 42*m^4 - 75*m^3 + 9*m

def lead (m:ℝ):ℝ := 1296*m^4 - 324*m^3 - 378*m^2 + 48*m + 30

def aa (m:ℝ):ℝ := -1296*m^7 + 2268*m^6 - 216*m^5 - 636*m^4 + 168*m^3

def bb (m:ℝ):ℝ := 432*m^6 - 684*m^5 - 30*m^4 + 190*m^3 - 28*m^2

def cc (m:ℝ):ℝ := -576*m^5 + 384*m^4 + 68*m^3 - 94*m^2 + 18*m

def dd (m:ℝ):ℝ := 1008*m^5 - 564*m^4 - 92*m^3 + 132*m^2 - 36*m

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (3+u)):=by
  have E:(scale (3+u))=72*u^5 + 1122*u^4 + 6909*u^3 + 21033*u^2 + 31680*u + 18900:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)):=by
  have E:(lead (3+u))=1296*u^4 + 15228*u^3 + 66690*u^2 + 129000*u + 93000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (3+u)):=by
  have E:(-cc (3+u))=576*u^5 + 8256*u^4 + 47164*u^3 + 134266*u^2 + 190518*u + 107820:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)):=by
  have E:(dd (3+u))=1008*u^5 + 14556*u^4 + 83860*u^3 + 241008*u^2 + 345600*u + 197856:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)-2*cc (3+u)):=by
  have E:(dd (3+u)-2*cc (3+u))=2160*u^5 + 31068*u^4 + 178188*u^3 + 509540*u^2 + 726636*u + 413496:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0)):=by
  have E:(lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0))=5184*u^6 + 94464*u^5 + 714300*u^4 + 2868650*u^3 + 6452884*u^2 + 7708506*u + 3820428:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=288*u^5 + 3912*u^4 + 20936*u^3 + 55048*u^2 + 70872*u + 35568:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (3+u)-dd (3+u)):=by
  have E:(-2*cc (3+u)-dd (3+u))=144*u^5 + 1956*u^4 + 10468*u^3 + 27524*u^2 + 35436*u + 17784:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7)):=by
  have E:(2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7))=432*u^5 + 5868*u^4 + 31404*u^3 + 82572*u^2 + 106308*u + 53352:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem face_raw (m k:ℝ)(hm:3≤ m)(k0:0≤ k)(kh:k≤ 3*m - 2):0≤ raw m 0 k k:=by
  have U:0≤ m-3:=by linarith
  have E:(3:ℝ)+(m-3)=m:=by ring
  have End:=face_end (m-3) U
  have End2:0≤ raw m 0 (3*m - 2) (3*m - 2):=by convert End using 1 <;> congr 1 <;> ring
  have V:0≤ 3*m - 2-k:=by linarith

  have C:=face_convex (m-3) U
  have B:=face_slope (m-3) U
  rw [E] at C
  have B2:0≤ 2*bb m+(4*cc m+2*dd m)*(3*m - 2):=by convert B using 1 <;> congr 1 <;> ring
  have Id:raw m 0 k k=raw m 0 (3*m - 2) (3*m - 2)+(2*bb m+(4*cc m+2*dd m)*(3*m - 2))*((3*m - 2)-k)+(-2*cc m-dd m)*((3*m - 2)-k)^2:=by unfold raw;ring
  rw [Id]
  exact add_nonneg (add_nonneg End2 (mul_nonneg B2 V)) (mul_nonneg C (sq_nonneg _))

abbrev excluded := R0Types.excluded

theorem face_nat (m k:ℕ)(hm:3≤ m)(hk:k≤ 3*m+0)(out:¬excluded m (0,k,k)):0≤ raw m 0 k k:=by
  simp only [excluded,R0Types.excluded] at out
  have K:k+2≤ 3*m+0:=by omega
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have KR:(k:ℝ)+2≤ 3*(m:ℝ)+0:=by exact_mod_cast K
  exact face_raw m k M (Nat.cast_nonneg k) (by linarith)

theorem d0_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 3) (u + 1) (u + 1) (u + 1)=6048*u^5 + 80424*u^4 + 420420*u^3 + 1076424*u^2 + 1343748*u + 649848:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=432*u^5 + 5652*u^4 + 28860*u^3 + 71298*u^2 + 84120*u + 37032:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=4752*u^5 + 71244*u^4 + 425208*u^3 + 1262670*u^2 + 1865388*u + 1096752:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 5)=14688*u^5 + 227160*u^4 + 1395852*u^3 + 4259448*u^2 + 6454284*u + 3885288:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 50112*t^2*u^4 + 364086*t^2*u^3 + 1267194*t^2*u^2 + 2135754*t^2*u + 1403892*t^2 + 17712*t*u^5 + 297180*t*u^4 + 1956306*t*u^3 + 6331530*t*u^2 + 10093158*t*u + 6349212*t + 29808*u^5 + 475524*u^4 + 3003300*u^3 + 9390474*u^2 + 14540688*u + 8923608:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u):=by
  have E:raw (t + u + 3) (u) (u) (u)=1296*t^7 + 7776*t^6*u + 24948*t^6 + 18144*t^5*u^2 + 128412*t^5*u + 204336*t^5 + 20736*t^4*u^3 + 248940*t^4*u^2 + 877590*t^4*u + 922416*t^4 + 11664*t^3*u^4 + 225828*t^3*u^3 + 1356912*t^3*u^2 + 3175014*t^3*u + 2476344*t^3 + 2592*t^2*u^5 + 93744*t^2*u^4 + 915246*t^2*u^3 + 3670320*t^2*u^2 + 6408246*t^2*u + 3949020*t^2 + 13392*t*u^5 + 248436*t*u^4 + 1634262*t*u^3 + 4922214*t*u^2 + 6834366*t*u + 3458376*t + 16848*u^5 + 216540*u^4 + 1083312*u^3 + 2615238*u^2 + 3004884*u + 1280448:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_nat (m k:ℕ)(hm:3≤ m)(out:¬excluded m (k,k+0,k+0)):0≤ raw m k ((k:ℝ)+0) ((k:ℝ)+0):=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-3:=by linarith
  simp only [excluded,R0Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d0_high ((m:ℝ)-3) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · have K:(0:ℝ)≤ k:=by positivity

    have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
    have V:0≤ (k:ℝ)-0:=by linarith
    have W:0≤ (m:ℝ)-k-3:=by linarith
    have T:=d0_lowtail ((k:ℝ)-0) ((m:ℝ)-k-3) V W
    convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d0_near0 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+1=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d0_near1 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · omega

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d0_near3 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d0_near4 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

theorem d1_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 3) (u + 1) (u + 1) (u + 2)=3888*u^5 + 53100*u^4 + 286766*u^3 + 764470*u^2 + 1004472*u + 519432:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=72*u^4 + 878*u^3 + 3930*u^2 + 7680*u + 5544:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=1296*u^5 + 18756*u^4 + 108146*u^3 + 310598*u^2 + 444396*u + 253440:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 5)=7776*u^5 + 116928*u^4 + 699938*u^3 + 2084614*u^2 + 3088620*u + 1821120:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 6)=19440*u^5 + 302364*u^4 + 1867622*u^3 + 5726118*u^2 + 8714352*u + 5266584:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 51408*t^2*u^4 + 379314*t^2*u^3 + 1333884*t^2*u^2 + 2264754*t^2*u + 1496892*t^2 + 19440*t*u^5 + 330588*t*u^4 + 2199030*t*u^3 + 7176326*t*u^2 + 11516994*t*u + 7285140*t + 36288*u^5 + 582840*u^4 + 3702566*u^3 + 11635250*u^2 + 18095592*u + 11147832:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u + 1):=by
  have E:raw (t + u + 3) (u) (u) (u + 1)=1296*t^7 + 7776*t^6*u + 24516*t^6 + 18144*t^5*u^2 + 124956*t^5*u + 197820*t^5 + 20736*t^4*u^3 + 239436*t^4*u^2 + 832410*t^4*u + 882642*t^4 + 11664*t^3*u^4 + 213732*t^3*u^3 + 1256580*t^3*u^2 + 2942526*t^3*u + 2351958*t^3 + 2592*t^2*u^5 + 86400*t^2*u^4 + 820170*t^2*u^3 + 3278190*t^2*u^2 + 5821604*t^2*u + 3743024*t^2 + 11664*t*u^5 + 211140*t*u^4 + 1388370*t*u^3 + 4251088*t*u^2 + 6112210*t*u + 3294336*t + 12960*u^5 + 170064*u^4 + 874442*u^3 + 2192078*u^2 + 2660772*u + 1237104:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_nat (m k:ℕ)(hm:3≤ m)(out:¬excluded m (k,k+0,k+1)):0≤ raw m k ((k:ℝ)+0) ((k:ℝ)+1):=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-3:=by linarith
  simp only [excluded,R0Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d1_high ((m:ℝ)-3) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · have K:(0:ℝ)≤ k:=by positivity

    have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
    have V:0≤ (k:ℝ)-0:=by linarith
    have W:0≤ (m:ℝ)-k-3:=by linarith
    have T:=d1_lowtail ((k:ℝ)-0) ((m:ℝ)-k-3) V W
    convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d1_near0 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+1=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d1_near1 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d1_near2 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d1_near3 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d1_near4 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

theorem d2_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=2016*u^5 + 27744*u^4 + 151170*u^3 + 407198*u^2 + 541596*u + 284160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=2880*u^5 + 42072*u^4 + 244806*u^3 + 709258*u^2 + 1023192*u + 588024:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 5) (u + 5)=11088*u^5 + 168468*u^4 + 1018410*u^3 + 3061310*u^2 + 4575252*u + 2719632:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 6) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 6) (u + 6)=24480*u^5 + 384720*u^4 + 2398362*u^3 + 7414230*u^2 + 11366820*u + 6915024:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 52704*t^2*u^4 + 394542*t^2*u^3 + 1400574*t^2*u^2 + 2393754*t^2*u + 1589892*t^2 + 21168*t*u^5 + 365292*t*u^4 + 2456982*t*u^3 + 8087812*t*u^2 + 13069830*t*u + 8314068*t + 43056*u^5 + 698604*u^4 + 4476030*u^3 + 14168158*u^2 + 22171896*u + 13732200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u + 1) (u + 1):=by
  have E:raw (t + u + 3) (u) (u + 1) (u + 1)=1296*t^7 + 7776*t^6*u + 24084*t^6 + 18144*t^5*u^2 + 121500*t^5*u + 190296*t^5 + 20736*t^4*u^3 + 229932*t^4*u^2 + 783486*t^4*u + 828312*t^4 + 11664*t^3*u^4 + 201636*t^3*u^3 + 1151352*t^3*u^2 + 2667042*t^3*u + 2143712*t^3 + 2592*t^2*u^5 + 79056*t^2*u^4 + 722790*t^2*u^3 + 2844408*t^2*u^2 + 5050072*t^2*u + 3296020*t^2 + 9936*t*u^5 + 173988*t*u^4 + 1129938*t*u^3 + 3461762*t*u^2 + 5037038*t*u + 2784696*t + 9360*u^5 + 124260*u^4 + 648402*u^3 + 1656910*u^2 + 2064060*u + 995904:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_nat (m k:ℕ)(hm:3≤ m)(out:¬excluded m (k,k+1,k+1)):0≤ raw m k ((k:ℝ)+1) ((k:ℝ)+1):=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-3:=by linarith
  simp only [excluded,R0Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d2_high ((m:ℝ)-3) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · have K:(0:ℝ)≤ k:=by positivity

    have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
    have V:0≤ (k:ℝ)-0:=by linarith
    have W:0≤ (m:ℝ)-k-3:=by linarith
    have T:=d2_lowtail ((k:ℝ)-0) ((m:ℝ)-k-3) V W
    convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d2_near0 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · omega

    · have KR:(k:ℝ)+0=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d2_near2 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d2_near3 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d2_near4 ((m:ℝ)-3) U
      convert T using 1 <;> congr 1 <;> linarith

theorem diag_nat (m x y z:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(close:z≤ x+1)(out:¬excluded m (x,y,z)):0≤ raw m x y z:=by
  have E:(y=x∧z=x)∨(y=x∧z=x+1)∨(y=x+1∧z=x+1):=by omega
  rcases E with ⟨H1,H2⟩|⟨H1,H2⟩|⟨H1,H2⟩
  · rw [H1,H2] at out ⊢
    simpa using d0_nat m x hm (by simpa using out)
  · rw [H1,H2] at out ⊢
    simpa using d1_nat m x hm (by simpa using out)
  · rw [H1,H2] at out ⊢
    simpa using d2_nat m x hm (by simpa using out)

theorem neighbor0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 8) (3*u + 9):=by
  have E:raw (u + 3) (0) (3*u + 8) (3*u + 9)=504*u^5 + 7278*u^4 + 41930*u^3 + 120504*u^2 + 172800*u + 98928:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 8)=648*u^5 + 9234*u^4 + 52398*u^3 + 148028*u^2 + 208236*u + 116712:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=288*u^5 + 3912*u^4 + 20936*u^3 + 55048*u^2 + 70872*u + 35568:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 9)=2160*u^5 + 31068*u^4 + 178188*u^3 + 509540*u^2 + 726636*u + 413496:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 8)=5184*u^6 + 89280*u^5 + 638268*u^4 + 2424518*u^3 + 5161436*u^2 + 5839224*u + 2742960:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 9)=5184*u^6 + 92664*u^5 + 687042*u^4 + 2704482*u^3 + 5961452*u^2 + 6977424*u + 3388032:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 8)=5184*u^6 + 87048*u^5 + 606006*u^4 + 2238882*u^3 + 4629952*u^2 + 5082060*u + 2313528:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 7)=5184*u^6 + 83808*u^5 + 560484*u^4 + 1984614*u^3 + 3924150*u^2 + 4108296*u + 1779240:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 9)=5184*u^6 + 91440*u^5 + 668040*u^4 + 2587478*u^3 + 5604286*u^2 + 6436860*u + 3063456:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 9) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 9) (3*u + 9)=5184*u^6 + 95040*u^5 + 722556*u^4 + 2915814*u^3 + 6587150*u^2 + 7899024*u + 3928248:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=4752*u^5 + 71244*u^4 + 425208*u^3 + 1262670*u^2 + 1865388*u + 1096752:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 4) (u + 4)=2160*u^5 + 29412*u^4 + 158732*u^3 + 424378*u^2 + 562032*u + 294936:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 4)=720*u^5 + 11004*u^4 + 67224*u^3 + 205094*u^2 + 312276*u + 189696:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=432*u^5 + 5652*u^4 + 28860*u^3 + 71298*u^2 + 84120*u + 37032:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=72*u^4 + 878*u^3 + 3930*u^2 + 7680*u + 5544:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 3) (u + 4)=864*u^5 + 11952*u^4 + 65814*u^3 + 180470*u^2 + 246636*u + 134496:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 4) (u + 4)=2592*u^5 + 33264*u^4 + 166986*u^3 + 408030*u^2 + 481908*u + 217488:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 4)=1728*u^5 + 26568*u^4 + 162962*u^3 + 498250*u^2 + 758952*u + 460536:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=2016*u^5 + 27744*u^4 + 151170*u^3 + 407198*u^2 + 541596*u + 284160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 3)=1296*u^5 + 18900*u^4 + 109902*u^3 + 318458*u^2 + 459756*u + 264528:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 4)=1584*u^5 + 21660*u^4 + 117810*u^3 + 318874*u^2 + 429912*u + 231192:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 3)=864*u^5 + 12024*u^4 + 66692*u^3 + 184400*u^2 + 254316*u + 140040:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=2880*u^5 + 42072*u^4 + 244806*u^3 + 709258*u^2 + 1023192*u + 588024:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=1296*u^5 + 18756*u^4 + 108146*u^3 + 310598*u^2 + 444396*u + 253440:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor_nat (m x y z i j k:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+0)(out:¬excluded m (x,y,z))(e:excluded m (i,j,k))
    (xi:x≤ i+1)(ix:i≤ x+1)(yj:y≤ j+1)(jy:j≤ y+1)(zk:z≤ k+1)(kz:k≤ z+1):0≤ raw m x y z:=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-3:=by linarith
  have Q:=R0Types.neighbor_type m x y z i j k hm xy yz zL out e xi ix yj jy zk kz
  unfold R0Types.neighborTypes at Q

  rcases Q with ⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor0 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 2 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor1 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 2 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 2 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor2 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 2 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor3 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor4 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor5 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 2 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor6 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 2 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 2 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor7 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 2 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor8 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor9 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor10 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor11 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor12 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor13 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor14 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor15 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 2 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor16 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 2 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor17 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 2 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor18 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 2 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor19 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 2 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor20 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 2 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor21 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor22 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor23 ((m:ℝ)-3) U
    convert T using 1 <;> congr 1 <;> linarith

theorem all_raw (m x y z:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+0)(out:¬excluded m (x,y,z)):0≤ raw m x y z:=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-3:=by linarith
  have E:(3:ℝ)+((m:ℝ)-3)=m:=by ring
  have A:=lead_pos ((m:ℝ)-3) U
  have C:=cc_nonpos ((m:ℝ)-3) U
  have D:=dd_pos ((m:ℝ)-3) U
  have T:=threshold_pos ((m:ℝ)-3) U
  have B:=end_pos ((m:ℝ)-3) U
  rw [E] at A C D T B
  let a:=aa m/lead m
  let b:=bb m/lead m
  let c:=cc m/lead m
  let d:=dd m/lead m
  have Eq (i j k:ℝ):lead m*residual a b c d i j k=raw m i j k:=raw_eq m i j k A.ne'
  have cn:c≤ 0:=div_nonpos_of_nonpos_of_nonneg (by linarith) A.le
  have dp:0<d:=div_pos D A
  have tp:0<d-2*c:=by
    apply pos_of_mul_pos_right _ A.le
    show 0<lead m*(d-2*c)
    have V:lead m*(d-2*c)=dd m-2*cc m:=by dsimp [c,d];field_simp [A.ne'] <;> ring
    rwa [V]
  have ep:0<((3*m+0:ℕ):ℝ)^2-b-2*d*(3*m+0:ℕ):=by
    apply pos_of_mul_pos_right _ A.le
    push_cast
    have V:lead m*((3*(m:ℝ)+0)^2-b-2*d*(3*(m:ℝ)+0))=lead m*(3*(m:ℝ)+0)^2-bb m-2*dd m*(3*(m:ℝ)+0):=by dsimp [b,d];field_simp [A.ne'] <;> ring
    rw [V]
    exact B
  have H:=excluded_grid_reduction (3*m+0) a b c d (excluded m) cn dp tp ep
    (by intro k hk ho;apply nonneg_of_mul_nonneg_right _ A;rw [Eq];exact face_nat m k hm hk ho)
    (by intro i j k ij jk kL cl ho;apply nonneg_of_mul_nonneg_right _ A;rw [Eq];exact diag_nat m i j k hm ij jk cl ho)
    (by intro i j k a b c ij jk kL ho he ia ai jb bj kc ck;apply nonneg_of_mul_nonneg_right _ A;rw [Eq];exact neighbor_nat m i j k a b c hm ij jk kL ho he ia ai jb bj kc ck)
    x y z xy yz zL out
  rw [←Eq]
  exact mul_nonneg A.le H
#print axioms all_raw

def lambdaNum (m:ℝ):ℝ:=0
def lambdaDen (m:ℝ):ℝ:=1
def lambda (m:ℝ):ℝ:=lambdaNum m/lambdaDen m

theorem lambda_num (m:ℝ)(hm:3≤ m):0≤ lambdaNum m:=by
  let u:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaNum m=0:=by unfold lambdaNum <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_den (m:ℝ)(hm:3≤ m):0< lambdaDen m:=by
  let u:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaDen m=1:=by unfold lambdaDen <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_nn (m:ℝ)(hm:3≤ m):0≤ lambda m:=div_nonneg (lambda_num m hm) (lambda_den m hm).le

def mask : Fin 4  →  ℝ:=![-1,-1,1,-1]

theorem raw_formula (m x y z:ℝ)(hm:3≤ m):
    raw m x y z=scale m*(R0Coord.hcoef m*residual (R0.a m) (R0.b m) (R0.c m) (R0.d m) x y z-1-
      (∑i:Fin 4,mask i*R0Coord.alpha m x y z i)+lambda m*R0Coord.alpha m x y z 0):=by
  have M:2≤ m:=by linarith
  have D: R0Coord.coordDen m≠ 0:=(R0Coord.coordDen_pos m M).ne'
  have H: R0Coord.hd m≠ 0:=(R0Coord.hd_pos m M).ne'
  have L: lambdaDen m≠ 0:=(lambda_den m hm).ne'
  have R: R0.den m≠ 0:=(R0.den_pos m M).ne'
  simp only [raw,lead,aa,bb,cc,dd,scale,R0Coord.hcoef,R0Coord.hn,R0Coord.alpha,R0Coord.coordNum,
    residual,R0.a,R0.b,R0.c,R0.d,R0.an,R0.bn,R0.cn,R0.dn,
    mask,lambda,lambdaNum,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  simp
  field_simp [D,H,L,R]
  simp only [R0Coord.coordDen,R0Coord.hd,lambdaDen,R0.den]
  ring

theorem signed_bound (m x y z:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+0)(out:¬excluded m (x,y,z)):
    1+∑i:Fin 4,mask i*R0Coord.alpha m x y z i ≤
      R0Coord.hcoef m*residual (R0.a m) (R0.b m) (R0.c m) (R0.d m) x y z+lambda m*R0Coord.alpha m x y z 0:=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-3:=by linarith
  have E:(3:ℝ)+((m:ℝ)-3)=m:=by ring
  have P:=scale_pos ((m:ℝ)-3) U
  rw [E] at P
  have A:=all_raw m x y z hm xy yz zL out
  rw [raw_formula m x y z M] at A
  have B:=nonneg_of_mul_nonneg_right A P
  linarith only [B]
#print axioms signed_bound
end
end MathProofs.CorrelationGapBlockMinimumGrid.R0Mask02
