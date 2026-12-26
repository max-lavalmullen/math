import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR1

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR1

namespace MathProofs.CorrelationGapBlockMinimumGrid.R1Mask02

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 72*m^5 - 42*m^4 - 75*m^3 + 9*m

def lead (m:ℝ):ℝ := 1296*m^4 + 972*m^3 - 198*m^2 - 144*m + 18

def aa (m:ℝ):ℝ := -1296*m^7 - 2052*m^6 - 1224*m^5 - 804*m^4 - 300*m^3 + 72*m^2 + 36*m

def bb (m:ℝ):ℝ := 432*m^6 + 612*m^5 + 318*m^4 + 230*m^3 + 68*m^2 - 30*m - 6

def cc (m:ℝ):ℝ := -576*m^5 - 576*m^4 - 148*m^3 - 26*m^2 + 6

def dd (m:ℝ):ℝ := 1008*m^5 + 972*m^4 + 220*m^3 - 12*m^2 - 12*m

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (2+u)):=by
  have E:(scale (2+u))=72*u^5 + 678*u^4 + 2469*u^3 + 4302*u^2 + 3525*u + 1050:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)):=by
  have E:(lead (2+u))=1296*u^4 + 11340*u^3 + 36738*u^2 + 52200*u + 27450:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (2+u)):=by
  have E:(-cc (2+u))=576*u^5 + 6336*u^4 + 27796*u^3 + 60818*u^2 + 66392*u + 28930:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)):=by
  have E:(dd (2+u))=1008*u^5 + 11052*u^4 + 48316*u^3 + 105276*u^2 + 114324*u + 49496:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)-2*cc (2+u)):=by
  have E:(dd (2+u)-2*cc (2+u))=2160*u^5 + 23724*u^4 + 103908*u^3 + 226912*u^2 + 247108*u + 107356:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1)):=by
  have E:(lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1))=5184*u^6 + 70272*u^5 + 393444*u^4 + 1164002*u^3 + 1918084*u^2 + 1668106*u + 597740:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=288*u^5 + 3240*u^4 + 14552*u^3 + 32720*u^2 + 36920*u + 16728:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (2+u)-dd (2+u)):=by
  have E:(-2*cc (2+u)-dd (2+u))=144*u^5 + 1620*u^4 + 7276*u^3 + 16360*u^2 + 18460*u + 8364:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5)):=by
  have E:(2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5))=432*u^5 + 4860*u^4 + 21828*u^3 + 49080*u^2 + 55380*u + 25092:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u) (u)=12816*u^5 + 128748*u^4 + 508266*u^3 + 985392*u^2 + 938418*u + 351288:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=3744*u^5 + 39936*u^4 + 168990*u^3 + 354954*u^2 + 370530*u + 153942:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=1152*u^5 + 12648*u^4 + 54522*u^3 + 115146*u^2 + 118878*u + 47862:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 4)=7632*u^5 + 89724*u^4 + 415410*u^3 + 946632*u^2 + 1061514*u + 468528:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 39312*t^2*u^4 + 218754*t^2*u^3 + 574296*t^2*u^2 + 721554*t^2*u + 350052*t^2 + 14256*t*u^5 + 185940*t*u^4 + 937770*t*u^3 + 2297208*t*u^2 + 2741898*t*u + 1278672*t + 19296*u^5 + 237648*u^4 + 1145766*u^3 + 2706282*u^2 + 3134058*u + 1424598:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u - 1):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u - 1)=1296*t^7 + 7776*t^6*u + 21492*t^6 + 18144*t^5*u^2 + 114156*t^5*u + 150804*t^5 + 20736*t^4*u^3 + 230364*t^4*u^2 + 689130*t^4*u + 580674*t^4 + 11664*t^3*u^4 + 221076*t^3*u^3 + 1152900*t^3*u^2 + 2190714*t^3*u + 1325994*t^3 + 2592*t^2*u^5 + 100224*t^2*u^4 + 868698*t^2*u^3 + 2844510*t^2*u^2 + 3869784*t^2*u + 1797384*t^2 + 16848*t*u^5 + 281196*t*u^4 + 1491774*t*u^3 + 3461190*t*u^2 + 3603714*t*u + 1340766*t + 27072*u^5 + 257304*u^4 + 944850*u^3 + 1662282*u^2 + 1383414*u + 425238:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u) (u + 1)=9504*u^5 + 98424*u^4 + 402972*u^3 + 816076*u^2 + 818596*u + 325852:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=2160*u^5 + 24156*u^4 + 107472*u^3 + 237860*u^2 + 261944*u + 114824:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=3024*u^5 + 33732*u^4 + 148596*u^3 + 322924*u^2 + 345964*u + 146080:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 5)=11232*u^5 + 133128*u^4 + 621300*u^3 + 1427060*u^2 + 1613036*u + 717764:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 40608*t^2*u^4 + 230094*t^2*u^3 + 611034*t^2*u^2 + 773754*t^2*u + 377502*t^2 + 15984*t*u^5 + 212148*t*u^4 + 1083606*t*u^3 + 2680072*t*u^2 + 3222934*t*u + 1512040*t + 24624*u^5 + 305964*u^4 + 1486152*u^3 + 3532836*u^2 + 4114416*u + 1879752:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u)=1296*t^7 + 7776*t^6*u + 21060*t^6 + 18144*t^5*u^2 + 110700*t^5*u + 146448*t^5 + 20736*t^4*u^3 + 220860*t^4*u^2 + 655326*t^4*u + 565380*t^4 + 11664*t^3*u^4 + 208980*t^3*u^3 + 1072584*t^3*u^2 + 2065818*t^3*u + 1309796*t^3 + 2592*t^2*u^5 + 92880*t^2*u^4 + 787014*t^2*u^3 + 2598324*t^2*u^2 + 3658798*t^2*u + 1822136*t^2 + 15120*t*u^5 + 245340*t*u^4 + 1312914*t*u^3 + 3140012*t*u^2 + 3452954*t*u + 1410140*t + 22032*u^5 + 215028*u^4 + 818460*u^3 + 1514220*u^2 + 1356756*u + 468384:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u + 1) (u + 1)=6480*u^5 + 68388*u^4 + 286100*u^3 + 593684*u^2 + 611900*u + 250920:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=864*u^5 + 9960*u^4 + 45716*u^3 + 104428*u^2 + 118684*u + 53660:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=432*u^5 + 4236*u^4 + 16040*u^3 + 29004*u^2 + 24576*u + 7504:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 4) (u + 4)=5184*u^5 + 58992*u^4 + 265112*u^3 + 587840*u^2 + 642776*u + 277152:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 5) (u + 5)=15120*u^5 + 182004*u^4 + 860972*u^3 + 2001364*u^2 + 2286484*u + 1027304:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 41904*t^2*u^4 + 241434*t^2*u^3 + 647772*t^2*u^2 + 825954*t^2*u + 404952*t^2 + 17712*t*u^5 + 239652*t*u^4 + 1240782*t*u^3 + 3099674*t*u^2 + 3756170*t*u + 1772858*t + 30240*u^5 + 381048*u^4 + 1871660*u^3 + 4490004*u^2 + 5268900*u + 2422660:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u) (u):=by
  have E:raw (t + u + 2) (u - 1) (u) (u)=1296*t^7 + 7776*t^6*u + 20628*t^6 + 18144*t^5*u^2 + 107244*t^5*u + 141084*t^5 + 20736*t^4*u^3 + 211356*t^4*u^2 + 617778*t^4*u + 537738*t^4 + 11664*t^3*u^4 + 196884*t^3*u^3 + 987372*t^3*u^2 + 1902870*t^3*u + 1233942*t^3 + 2592*t^2*u^5 + 85536*t^2*u^4 + 703026*t^2*u^3 + 2312070*t^2*u^2 + 3305582*t^2*u + 1704874*t^2 + 13392*t*u^5 + 209628*t*u^4 + 1118682*t*u^3 + 2713342*t*u^2 + 3070366*t*u + 1312990*t + 17280*u^5 + 171744*u^4 + 669152*u^3 + 1276344*u^2 + 1191024*u + 434584:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 7)=2160*u^5 + 23724*u^4 + 103908*u^3 + 226912*u^2 + 247108*u + 107356:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=288*u^5 + 3240*u^4 + 14552*u^3 + 32720*u^2 + 36920*u + 16728:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 6)=648*u^5 + 7146*u^4 + 31434*u^3 + 68998*u^2 + 75622*u + 33112:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (0) (3*u + 6) (3*u + 7)=504*u^5 + 5526*u^4 + 24158*u^3 + 52638*u^2 + 57162*u + 24748:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 7) (3*u + 7)=5184*u^6 + 70848*u^5 + 399780*u^4 + 1191798*u^3 + 1978902*u^2 + 1734498*u + 626670:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 7)=5184*u^6 + 67248*u^5 + 359424*u^4 + 1013150*u^3 + 1588834*u^2 + 1314754*u + 448718:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 5)=5184*u^6 + 59616*u^5 + 280044*u^4 + 686598*u^3 + 924614*u^2 + 646514*u + 182582:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 6)=5184*u^6 + 62856*u^5 + 313398*u^4 + 822078*u^3 + 1195906*u^2 + 914242*u + 286720:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 7)=5184*u^6 + 68472*u^5 + 373266*u^4 + 1074678*u^3 + 1723050*u^2 + 1458234*u + 508764:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 6)=5184*u^6 + 65088*u^5 + 336996*u^4 + 920582*u^3 + 1398660*u^2 + 1119846*u + 368812:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=1152*u^5 + 12648*u^4 + 54522*u^3 + 115146*u^2 + 118878*u + 47862:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=3024*u^5 + 33732*u^4 + 148596*u^3 + 322924*u^2 + 345964*u + 146080:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 3)=864*u^5 + 8496*u^4 + 33150*u^3 + 64498*u^2 + 63058*u + 25006:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 4)=2160*u^5 + 21228*u^4 + 82340*u^3 + 158000*u^2 + 150692*u + 57516:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 3)=1728*u^5 + 21048*u^4 + 101546*u^3 + 242402*u^2 + 286142*u + 133566:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 4)=2448*u^5 + 30612*u^4 + 151212*u^3 + 368580*u^2 + 443124*u + 210168:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=3744*u^5 + 39936*u^4 + 168990*u^3 + 354954*u^2 + 370530*u + 153942:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=2160*u^5 + 24156*u^4 + 107472*u^3 + 237860*u^2 + 261944*u + 114824:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 3)=720*u^5 + 8436*u^4 + 39552*u^3 + 92632*u^2 + 108208*u + 50356:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 4)=1728*u^5 + 19584*u^4 + 88980*u^3 + 202472*u^2 + 230516*u + 104912:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=864*u^5 + 9960*u^4 + 45716*u^3 + 104428*u^2 + 118684*u + 53660:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=432*u^5 + 4236*u^4 + 16040*u^3 + 29004*u^2 + 24576*u + 7504:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 4)=2016*u^5 + 21144*u^4 + 87672*u^3 + 179644*u^2 + 181936*u + 72868:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 2) (u + 4)=1296*u^5 + 14028*u^4 + 60530*u^3 + 130240*u^2 + 139834*u + 59960:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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

def mask : Fin 4  →  ℝ:=![-1,-1,1,-1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R1Mask02
