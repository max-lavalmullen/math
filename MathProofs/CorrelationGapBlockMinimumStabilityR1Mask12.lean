import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR1

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR1

namespace MathProofs.CorrelationGapBlockMinimumGrid.R1Mask12

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 72*m^5 - 42*m^4 - 75*m^3 + 9*m

def lead (m:ℝ):ℝ := 1296*m^4 + 972*m^3 - 198*m^2 - 144*m + 18

def aa (m:ℝ):ℝ := -1296*m^7 - 2484*m^6 - 1476*m^5 + 72*m^4 + 114*m^3 - 72*m^2 - 18*m

def bb (m:ℝ):ℝ := 432*m^6 + 756*m^5 + 426*m^4 - 104*m^3 - 62*m^2 + 30*m + 6

def cc (m:ℝ):ℝ := -576*m^5 - 624*m^4 - 104*m^3 + 20*m^2 - 18*m - 6

def dd (m:ℝ):ℝ := 1008*m^5 + 1020*m^4 + 104*m^3 + 12*m^2 + 48*m

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (2+u)):=by
  have E:(scale (2+u))=72*u^5 + 678*u^4 + 2469*u^3 + 4302*u^2 + 3525*u + 1050:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)):=by
  have E:(lead (2+u))=1296*u^4 + 11340*u^3 + 36738*u^2 + 52200*u + 27450:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (2+u)):=by
  have E:(-cc (2+u))=576*u^5 + 6384*u^4 + 28136*u^3 + 61660*u^2 + 67234*u + 29210:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)):=by
  have E:(dd (2+u))=1008*u^5 + 11100*u^4 + 48584*u^3 + 105756*u^2 + 114624*u + 49552:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)-2*cc (2+u)):=by
  have E:(dd (2+u)-2*cc (2+u))=2160*u^5 + 23868*u^4 + 104856*u^3 + 229076*u^2 + 249092*u + 107972:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1)):=by
  have E:(lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1))=5184*u^6 + 69840*u^5 + 389616*u^4 + 1151080*u^3 + 1897586*u^2 + 1653062*u + 593680:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=144*u^5 + 1980*u^4 + 10438*u^3 + 26524*u^2 + 32638*u + 15636:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (2+u)-dd (2+u)):=by
  have E:(-2*cc (2+u)-dd (2+u))=144*u^5 + 1668*u^4 + 7688*u^3 + 17564*u^2 + 19844*u + 8868:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5)):=by
  have E:(2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5))=432*u^5 + 5004*u^4 + 23064*u^3 + 52692*u^2 + 59532*u + 26604:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_raw (m k:ℝ)(hm:2≤ m)(k0:0≤ k)(kh:k≤ 3*m - 1):0≤ raw m 0 k k:=by
  have U:0≤ m-2:=by linarith
  have E:(2:ℝ)+(m-2)=m:=by ring
  have End:=face_end (m-2) U
  have End2:0≤ raw m 0 (3*m - 1) (3*m - 1):=by convert End using 1 <;> congr 1 <;> ring
  have V:0≤ 3*m - 1-k:=by linarith

  have C:=face_convex (m-2) U
  have B:=face_slope (m-2) U
  rw [E] at C
  have B2:0≤ 2*bb m+(4*cc m+2*dd m)*(3*m - 1):=by convert B using 1 <;> congr 1 <;> ring
  have Id:raw m 0 k k=raw m 0 (3*m - 1) (3*m - 1)+(2*bb m+(4*cc m+2*dd m)*(3*m - 1))*((3*m - 1)-k)+(-2*cc m-dd m)*((3*m - 1)-k)^2:=by unfold raw;ring
  rw [Id]
  exact add_nonneg (add_nonneg End2 (mul_nonneg B2 V)) (mul_nonneg C (sq_nonneg _))

abbrev excluded := R1Types.excluded

theorem face_nat (m k:ℕ)(hm:2≤ m)(hk:k≤ 3*m+1)(out:¬excluded m (0,k,k)):0≤ raw m 0 k k:=by
  simp only [excluded,R1Types.excluded] at out
  have K:k+2≤ 3*m+1:=by omega
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have KR:(k:ℝ)+2≤ 3*(m:ℝ)+1:=by exact_mod_cast K
  exact face_raw m k M (Nat.cast_nonneg k) (by linarith)

theorem d0_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u) (u) (u):=by
  have E:raw (u + 2) (u) (u) (u)=13824*u^5 + 138528*u^4 + 545736*u^3 + 1055016*u^2 + 999324*u + 370356:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=4320*u^5 + 45504*u^4 + 189978*u^3 + 392982*u^2 + 402882*u + 163854:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=864*u^5 + 9792*u^4 + 43842*u^3 + 96498*u^2 + 103878*u + 43494:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 4)=6912*u^5 + 82656*u^4 + 389544*u^3 + 902904*u^2 + 1027716*u + 459036:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 39312*t^2*u^4 + 218970*t^2*u^3 + 575382*t^2*u^2 + 723180*t^2*u + 350724*t^2 + 13824*t*u^5 + 181728*t*u^4 + 923232*t*u^3 + 2275386*t*u^2 + 2727978*t*u + 1275564*t + 18144*u^5 + 226368*u^4 + 1105146*u^3 + 2639646*u^2 + 3084714*u + 1411326:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u - 1):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u - 1)=1296*t^7 + 7776*t^6*u + 21924*t^6 + 18144*t^5*u^2 + 116316*t^5*u + 156672*t^5 + 20736*t^4*u^3 + 234684*t^4*u^2 + 713826*t^4*u + 612882*t^4 + 11664*t^3*u^4 + 225396*t^3*u^3 + 1193220*t^3*u^2 + 2300244*t^3*u + 1416858*t^3 + 2592*t^2*u^5 + 102384*t^2*u^4 + 900162*t^2*u^3 + 2980938*t^2*u^2 + 4104270*t^2*u + 1934880*t^2 + 17280*t*u^5 + 292608*t*u^4 + 1564872*t*u^3 + 3659196*t*u^2 + 3843930*t*u + 1444650*t + 28512*u^5 + 271296*u^4 + 999234*u^3 + 1765674*u^2 + 1476126*u + 454806:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_nat (m k:ℕ)(hm:2≤ m)(out:¬excluded m (k,k+0,k+0)):0≤ raw m k ((k:ℝ)+0) ((k:ℝ)+0):=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-2:=by linarith
  simp only [excluded,R1Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d0_high ((m:ℝ)-2) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · have K:(-1:ℝ)≤ k:=by have K0:0≤ (k:ℝ):=Nat.cast_nonneg k; linarith

    have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
    have V:0≤ (k:ℝ)-(-1):=by linarith
    have W:0≤ (m:ℝ)-k-3:=by linarith
    have T:=d0_lowtail ((k:ℝ)-(-1)) ((m:ℝ)-k-3) V W
    convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d0_near0 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+1=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d0_near1 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · omega

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d0_near3 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d0_near4 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

theorem d1_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u) (u) (u + 1):=by
  have E:raw (u + 2) (u) (u) (u + 1)=10368*u^5 + 106848*u^4 + 435216*u^3 + 875648*u^2 + 870284*u + 341924:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=2592*u^5 + 28368*u^4 + 123378*u^3 + 266560*u^2 + 286162*u + 122188:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=2592*u^5 + 29520*u^4 + 133122*u^3 + 296396*u^2 + 324998*u + 140060:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 5)=10368*u^5 + 124704*u^4 + 590784*u^3 + 1376176*u^2 + 1574356*u + 707068:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 40608*t^2*u^4 + 230310*t^2*u^3 + 612120*t^2*u^2 + 775380*t^2*u + 378174*t^2 + 15552*t*u^5 + 207936*t*u^4 + 1069212*t*u^3 + 2658974*t*u^2 + 3210098*t*u + 1509380*t + 23328*u^5 + 293328*u^4 + 1441026*u^3 + 3459768*u^2 + 4061274*u + 1865724:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u)=1296*t^7 + 7776*t^6*u + 21492*t^6 + 18144*t^5*u^2 + 112860*t^5*u + 152172*t^5 + 20736*t^4*u^3 + 225180*t^4*u^2 + 679302*t^4*u + 596088*t^4 + 11664*t^3*u^4 + 213300*t^3*u^3 + 1111464*t^3*u^2 + 2169492*t^3*u + 1394566*t^3 + 2592*t^2*u^5 + 95040*t^2*u^4 + 817038*t^2*u^3 + 2726184*t^2*u^2 + 3875726*t^2*u + 1947772*t^2 + 15552*t*u^5 + 256032*t*u^4 + 1380444*t*u^3 + 3321184*t*u^2 + 3670534*t*u + 1503274*t + 23328*u^5 + 227664*u^4 + 867474*u^3 + 1606836*u^2 + 1439166*u + 494508:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_nat (m k:ℕ)(hm:2≤ m)(out:¬excluded m (k,k+0,k+1)):0≤ raw m k ((k:ℝ)+0) ((k:ℝ)+1):=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-2:=by linarith
  simp only [excluded,R1Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d1_high ((m:ℝ)-2) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · have K:(-1:ℝ)≤ k:=by have K0:0≤ (k:ℝ):=Nat.cast_nonneg k; linarith

    have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
    have V:0≤ (k:ℝ)-(-1):=by linarith
    have W:0≤ (m:ℝ)-k-3:=by linarith
    have T:=d1_lowtail ((k:ℝ)-(-1)) ((m:ℝ)-k-3) V W
    convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d1_near0 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+1=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d1_near1 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · omega

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d1_near3 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d1_near4 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

theorem d2_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u) (u + 1) (u + 1)=7200*u^5 + 75408*u^4 + 312850*u^3 + 642724*u^2 + 654070*u + 263940:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=1152*u^5 + 12768*u^4 + 56272*u^3 + 123320*u^2 + 134468*u + 58420:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=288*u^5 + 2832*u^4 + 10834*u^3 + 19920*u^2 + 17226*u + 5348:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 4) (u + 4)=4608*u^5 + 53376*u^4 + 244576*u^3 + 552952*u^2 + 615544*u + 269424:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 5) (u + 5)=14112*u^5 + 172176*u^4 + 825538*u^3 + 1942844*u^2 + 2242622*u + 1015348:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 41904*t^2*u^4 + 241650*t^2*u^3 + 648858*t^2*u^2 + 827580*t^2*u + 405624*t^2 + 17280*t*u^5 + 235440*t*u^4 + 1226532*t*u^3 + 3079300*t*u^2 + 3744418*t*u + 1770646*t + 28800*u^5 + 367008*u^4 + 1821760*u^3 + 4410024*u^2 + 5211660*u + 2407820:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u) (u):=by
  have E:raw (t + u + 2) (u - 1) (u) (u)=1296*t^7 + 7776*t^6*u + 21060*t^6 + 18144*t^5*u^2 + 109404*t^5*u + 146664*t^5 + 20736*t^4*u^3 + 215676*t^4*u^2 + 641034*t^4*u + 566898*t^4 + 11664*t^3*u^4 + 201204*t^3*u^3 + 1024812*t^3*u^2 + 2000496*t^3*u + 1312350*t^3 + 2592*t^2*u^5 + 87696*t^2*u^4 + 731610*t^2*u^3 + 2431074*t^2*u^2 + 3504148*t^2*u + 1818170*t^2 + 13824*t*u^5 + 219600*t*u^4 + 1180452*t*u^3 + 2876876*t*u^2 + 3264350*t*u + 1395074*t + 18432*u^5 + 182976*u^4 + 712528*u^3 + 1357704*u^2 + 1262832*u + 457208:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_nat (m k:ℕ)(hm:2≤ m)(out:¬excluded m (k,k+1,k+1)):0≤ raw m k ((k:ℝ)+1) ((k:ℝ)+1):=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-2:=by linarith
  simp only [excluded,R1Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d2_high ((m:ℝ)-2) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · have K:(-1:ℝ)≤ k:=by have K0:0≤ (k:ℝ):=Nat.cast_nonneg k; linarith

    have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
    have V:0≤ (k:ℝ)-(-1):=by linarith
    have W:0≤ (m:ℝ)-k-3:=by linarith
    have T:=d2_lowtail ((k:ℝ)-(-1)) ((m:ℝ)-k-3) V W
    convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d2_near0 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+1=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d2_near1 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d2_near2 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d2_near3 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d2_near4 ((m:ℝ)-2) U
      convert T using 1 <;> congr 1 <;> linarith

theorem diag_nat (m x y z:ℕ)(hm:2≤ m)(xy:x≤ y)(yz:y≤ z)(close:z≤ x+1)(out:¬excluded m (x,y,z)):0≤ raw m x y z:=by
  have E:(y=x∧z=x)∨(y=x∧z=x+1)∨(y=x+1∧z=x+1):=by omega
  rcases E with ⟨H1,H2⟩|⟨H1,H2⟩|⟨H1,H2⟩
  · rw [H1,H2] at out ⊢
    simpa using d0_nat m x hm (by simpa using out)
  · rw [H1,H2] at out ⊢
    simpa using d1_nat m x hm (by simpa using out)
  · rw [H1,H2] at out ⊢
    simpa using d2_nat m x hm (by simpa using out)

theorem neighbor0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 7):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 7)=2016*u^5 + 22512*u^4 + 99918*u^3 + 220472*u^2 + 242042*u + 105872:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=144*u^5 + 1980*u^4 + 10438*u^3 + 26524*u^2 + 32638*u + 15636:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 6)=504*u^5 + 5862*u^4 + 27042*u^3 + 61838*u^2 + 70106*u + 31544:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (0) (3*u + 6) (3*u + 7)=360*u^5 + 4194*u^4 + 19354*u^3 + 44274*u^2 + 50262*u + 22676:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 7) (3*u + 7)=5184*u^6 + 70272*u^5 + 394644*u^4 + 1174278*u^3 + 1950642*u^2 + 1713246*u + 620790:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 7)=5184*u^6 + 66672*u^5 + 354528*u^4 + 997114*u^3 + 1563698*u^2 + 1296086*u + 443566:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 5)=5184*u^6 + 59040*u^5 + 275196*u^4 + 670974*u^3 + 900682*u^2 + 629230*u + 177934:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 6)=5184*u^6 + 62280*u^5 + 308478*u^4 + 805908*u^3 + 1170530*u^2 + 895424*u + 281540:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 7)=5184*u^6 + 67896*u^5 + 368202*u^4 + 1057560*u^3 + 1695510*u^2 + 1437432*u + 502968:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 6)=5184*u^6 + 64512*u^5 + 331956*u^4 + 903598*u^3 + 1371360*u^2 + 1099194*u + 363044:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=864*u^5 + 9792*u^4 + 43842*u^3 + 96498*u^2 + 103878*u + 43494:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=2592*u^5 + 29520*u^4 + 133122*u^3 + 296396*u^2 + 324998*u + 140060:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 3)=864*u^5 + 8640*u^4 + 34098*u^3 + 66662*u^2 + 65042*u + 25622:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 4)=2016*u^5 + 20112*u^4 + 79030*u^3 + 153244*u^2 + 147310*u + 56592:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 3)=2016*u^5 + 24000*u^4 + 113050*u^3 + 263458*u^2 + 303910*u + 138942:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 4)=2592*u^5 + 32400*u^4 + 158994*u^3 + 383676*u^2 + 456126*u + 214116:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=4320*u^5 + 45504*u^4 + 189978*u^3 + 392982*u^2 + 402882*u + 163854:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=2592*u^5 + 28368*u^4 + 123378*u^3 + 266560*u^2 + 286162*u + 122188:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 3)=864*u^5 + 9936*u^4 + 45438*u^3 + 103400*u^2 + 117242*u + 53072:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 4)=1728*u^5 + 19872*u^4 + 90876*u^3 + 206800*u^2 + 234484*u + 106144:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=1152*u^5 + 12768*u^4 + 56272*u^3 + 123320*u^2 + 134468*u + 58420:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=288*u^5 + 2832*u^4 + 10834*u^3 + 19920*u^2 + 17226*u + 5348:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 4)=1728*u^5 + 18432*u^4 + 77940*u^3 + 163160*u^2 + 168920*u + 69116:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 2) (u + 4)=1152*u^5 + 12768*u^4 + 56272*u^3 + 123320*u^2 + 134468*u + 58420:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor_nat (m x y z i j k:ℕ)(hm:2≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+1)(out:¬excluded m (x,y,z))(e:excluded m (i,j,k))
    (xi:x≤ i+1)(ix:i≤ x+1)(yj:y≤ j+1)(jy:j≤ y+1)(zk:z≤ k+1)(kz:k≤ z+1):0≤ raw m x y z:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-2:=by linarith
  have Q:=R1Types.neighbor_type m x y z i j k hm xy yz zL out e xi ix yj jy zk kz
  unfold R1Types.neighborTypes at Q

  rcases Q with ⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor0 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor1 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor2 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor3 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor4 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor5 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor6 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor7 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor8 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor9 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor10 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor11 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor12 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor13 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor14 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor15 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor16 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor17 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor18 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor19 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor20 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor21 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor22 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor23 ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith

theorem all_raw (m x y z:ℕ)(hm:2≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+1)(out:¬excluded m (x,y,z)):0≤ raw m x y z:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-2:=by linarith
  have E:(2:ℝ)+((m:ℝ)-2)=m:=by ring
  have A:=lead_pos ((m:ℝ)-2) U
  have C:=cc_nonpos ((m:ℝ)-2) U
  have D:=dd_pos ((m:ℝ)-2) U
  have T:=threshold_pos ((m:ℝ)-2) U
  have B:=end_pos ((m:ℝ)-2) U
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
  have ep:0<((3*m+1:ℕ):ℝ)^2-b-2*d*(3*m+1:ℕ):=by
    apply pos_of_mul_pos_right _ A.le
    push_cast
    have V:lead m*((3*(m:ℝ)+1)^2-b-2*d*(3*(m:ℝ)+1))=lead m*(3*(m:ℝ)+1)^2-bb m-2*dd m*(3*(m:ℝ)+1):=by dsimp [b,d];field_simp [A.ne'] <;> ring
    rw [V]
    exact B
  have H:=excluded_grid_reduction (3*m+1) a b c d (excluded m) cn dp tp ep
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

theorem lambda_num (m:ℝ)(hm:2≤ m):0≤ lambdaNum m:=by
  let u:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaNum m=0:=by unfold lambdaNum <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_den (m:ℝ)(hm:2≤ m):0< lambdaDen m:=by
  let u:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaDen m=1:=by unfold lambdaDen <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_nn (m:ℝ)(hm:2≤ m):0≤ lambda m:=div_nonneg (lambda_num m hm) (lambda_den m hm).le

def mask : Fin 4  →  ℝ:=![1,1,-1,-1]

theorem raw_formula (m x y z:ℝ)(hm:2≤ m):
    raw m x y z=scale m*(R1Coord.hcoef m*residual (R1.a m) (R1.b m) (R1.c m) (R1.d m) x y z-1-
      (∑i:Fin 4,mask i*R1Coord.alpha m x y z i)+lambda m*R1Coord.alpha m x y z 0):=by
  have M:2≤ m:=by linarith
  have D: R1Coord.coordDen m≠ 0:=(R1Coord.coordDen_pos m M).ne'
  have H: R1Coord.hd m≠ 0:=(R1Coord.hd_pos m M).ne'
  have L: lambdaDen m≠ 0:=(lambda_den m hm).ne'
  have R: R1.den m≠ 0:=(R1.den_pos m M).ne'
  simp only [raw,lead,aa,bb,cc,dd,scale,R1Coord.hcoef,R1Coord.hn,R1Coord.alpha,R1Coord.coordNum,
    residual,R1.a,R1.b,R1.c,R1.d,R1.an,R1.bn,R1.cn,R1.dn,
    mask,lambda,lambdaNum,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  simp
  field_simp [D,H,L,R]
  simp only [R1Coord.coordDen,R1Coord.hd,lambdaDen,R1.den]
  ring

theorem signed_bound (m x y z:ℕ)(hm:2≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+1)(out:¬excluded m (x,y,z)):
    1+∑i:Fin 4,mask i*R1Coord.alpha m x y z i ≤
      R1Coord.hcoef m*residual (R1.a m) (R1.b m) (R1.c m) (R1.d m) x y z+lambda m*R1Coord.alpha m x y z 0:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-2:=by linarith
  have E:(2:ℝ)+((m:ℝ)-2)=m:=by ring
  have P:=scale_pos ((m:ℝ)-2) U
  rw [E] at P
  have A:=all_raw m x y z hm xy yz zL out
  rw [raw_formula m x y z M] at A
  have B:=nonneg_of_mul_nonneg_right A P
  linarith only [B]
#print axioms signed_bound
end
end MathProofs.CorrelationGapBlockMinimumGrid.R1Mask12
