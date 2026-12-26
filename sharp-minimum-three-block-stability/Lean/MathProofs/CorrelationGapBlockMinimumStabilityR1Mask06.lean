import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR1

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR1

namespace MathProofs.CorrelationGapBlockMinimumGrid.R1Mask06

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 72*m^5 - 42*m^4 - 75*m^3 + 9*m

def lead (m:ℝ):ℝ := 1296*m^4 + 972*m^3 - 198*m^2 - 144*m + 18

def aa (m:ℝ):ℝ := -1296*m^7 - 1836*m^6 - 1458*m^5 - 912*m^4 - 246*m^3 + 72*m^2 + 36*m

def bb (m:ℝ):ℝ := 432*m^6 + 468*m^5 + 474*m^4 + 302*m^3 + 32*m^2 - 30*m - 6

def cc (m:ℝ):ℝ := -576*m^5 - 576*m^4 - 148*m^3 - 26*m^2 + 6

def dd (m:ℝ):ℝ := 1008*m^5 + 1044*m^4 + 142*m^3 - 48*m^2 + 6*m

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
  have E:(dd (2+u))=1008*u^5 + 11124*u^4 + 48814*u^3 + 106500*u^2 + 115566*u + 49916:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)-2*cc (2+u)):=by
  have E:(dd (2+u)-2*cc (2+u))=2160*u^5 + 23796*u^4 + 104406*u^3 + 228136*u^2 + 248350*u + 107776:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1)):=by
  have E:(lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1))=5184*u^6 + 69984*u^5 + 390732*u^4 + 1154126*u^3 + 1900876*u^2 + 1654006*u + 593540:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=432*u^5 + 4452*u^4 + 18494*u^3 + 38876*u^2 + 41486*u + 17988:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (2+u)-dd (2+u)):=by
  have E:(-2*cc (2+u)-dd (2+u))=144*u^5 + 1548*u^4 + 6778*u^3 + 15136*u^2 + 17218*u + 7944:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5)):=by
  have E:(2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5))=576*u^5 + 6000*u^4 + 25272*u^3 + 54012*u^2 + 58704*u + 25932:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u) (u)=12816*u^5 + 127884*u^4 + 502290*u^3 + 970704*u^2 + 923514*u + 346248:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=3744*u^5 + 39720*u^4 + 167496*u^3 + 351282*u^2 + 366804*u + 152682:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=1152*u^5 + 12432*u^4 + 53028*u^3 + 111474*u^2 + 115152*u + 46602:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 4)=7632*u^5 + 88860*u^4 + 409434*u^3 + 931944*u^2 + 1046610*u + 463488:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 39096*t^2*u^4 + 217260*t^2*u^3 + 570624*t^2*u^2 + 717828*t^2*u + 348792*t^2 + 14256*t*u^5 + 184644*t*u^4 + 928806*t*u^3 + 2275176*t*u^2 + 2719542*t*u + 1271112*t + 19296*u^5 + 235704*u^4 + 1132320*u^3 + 2673234*u^2 + 3100524*u + 1413258:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u - 1):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u - 1)=1296*t^7 + 7776*t^6*u + 21276*t^6 + 18144*t^5*u^2 + 113292*t^5*u + 148014*t^5 + 20736*t^4*u^3 + 229068*t^4*u^2 + 679464*t^4*u + 566094*t^4 + 11664*t^3*u^4 + 220212*t^3*u^3 + 1140642*t^3*u^2 + 2148702*t^3*u + 1286790*t^3 + 2592*t^2*u^5 + 100008*t^2*u^4 + 862020*t^2*u^3 + 2802282*t^2*u^2 + 3781656*t^2*u + 1740720*t^2 + 16848*t*u^5 + 279900*t*u^4 + 1475034*t*u^3 + 3398820*t*u^2 + 3515262*t*u + 1299672*t + 27072*u^5 + 255360*u^4 + 931404*u^3 + 1629234*u^2 + 1349880*u + 413898:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u) (u + 1)=9504*u^5 + 97848*u^4 + 398988*u^3 + 806284*u^2 + 808660*u + 322492:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=2160*u^5 + 24084*u^4 + 106974*u^3 + 236636*u^2 + 260702*u + 114404:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=3024*u^5 + 33372*u^4 + 146106*u^3 + 316804*u^2 + 339754*u + 143980:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 5)=11232*u^5 + 131976*u^4 + 613332*u^3 + 1407476*u^2 + 1593164*u + 711044:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 40392*t^2*u^4 + 228600*t^2*u^3 + 607362*t^2*u^2 + 770028*t^2*u + 376242*t^2 + 15984*t*u^5 + 210708*t*u^4 + 1073646*t*u^3 + 2655592*t*u^2 + 3198094*t*u + 1503640*t + 24624*u^5 + 303588*u^4 + 1469718*u^3 + 3492444*u^2 + 4073430*u + 1865892:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u)=1296*t^7 + 7776*t^6*u + 20844*t^6 + 18144*t^5*u^2 + 109836*t^5*u + 143802*t^5 + 20736*t^4*u^3 + 219564*t^4*u^2 + 646236*t^4*u + 552228*t^4 + 11664*t^3*u^4 + 208116*t^3*u^3 + 1061190*t^3*u^2 + 2028522*t^3*u + 1276028*t^3 + 2592*t^2*u^5 + 92664*t^2*u^4 + 780912*t^2*u^3 + 2561676*t^2*u^2 + 3584530*t^2*u + 1775300*t^2 + 15120*t*u^5 + 244188*t*u^4 + 1298898*t*u^3 + 3089054*t*u^2 + 3381674*t*u + 1377338*t + 22032*u^5 + 213516*u^4 + 808002*u^3 + 1488516*u^2 + 1330674*u + 459564:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u + 1) (u + 1)=6480*u^5 + 68028*u^4 + 283610*u^3 + 587564*u^2 + 605690*u + 248820:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=864*u^5 + 9960*u^4 + 45716*u^3 + 104428*u^2 + 118684*u + 53660:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=432*u^5 + 4164*u^4 + 15542*u^3 + 27780*u^2 + 23334*u + 7084:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 4) (u + 4)=5184*u^5 + 58416*u^4 + 261128*u^3 + 578048*u^2 + 632840*u + 273792:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 5) (u + 5)=15120*u^5 + 180492*u^4 + 850514*u^3 + 1975660*u^2 + 2260402*u + 1018484:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6)=1296*t^3*u^4 + 11340*t^3*u^3 + 36738*t^3*u^2 + 52200*t^3*u + 27450*t^3 + 2592*t^2*u^5 + 41688*t^2*u^4 + 239940*t^2*u^3 + 644100*t^2*u^2 + 822228*t^2*u + 403692*t^2 + 17712*t*u^5 + 238068*t*u^4 + 1229826*t*u^3 + 3072746*t*u^2 + 3728846*t*u + 1763618*t + 30240*u^5 + 378168*u^4 + 1851740*u^3 + 4441044*u^2 + 5219220*u + 2405860:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u) (u):=by
  have E:raw (t + u + 2) (u - 1) (u) (u)=1296*t^7 + 7776*t^6*u + 20412*t^6 + 18144*t^5*u^2 + 106380*t^5*u + 138582*t^5 + 20736*t^4*u^3 + 210060*t^4*u^2 + 609264*t^4*u + 525942*t^4 + 11664*t^3*u^4 + 196020*t^3*u^3 + 976842*t^3*u^2 + 1870002*t^3*u + 1205112*t^3 + 2592*t^2*u^5 + 85320*t^2*u^4 + 697500*t^2*u^3 + 2280570*t^2*u^2 + 3243680*t^2*u + 1666642*t^2 + 13392*t*u^5 + 208620*t*u^4 + 1107102*t*u^3 + 2672302*t*u^2 + 3013810*t*u + 1287238*t + 17280*u^5 + 170592*u^4 + 661184*u^3 + 1256760*u^2 + 1171152*u + 427864:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 7)=2160*u^5 + 23796*u^4 + 104406*u^3 + 228136*u^2 + 248350*u + 107776:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=432*u^5 + 4452*u^4 + 18494*u^3 + 38876*u^2 + 41486*u + 17988:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 6)=720*u^5 + 7788*u^4 + 33654*u^3 + 72688*u^2 + 78526*u + 33952:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (0) (3*u + 6) (3*u + 7)=432*u^5 + 4884*u^4 + 21938*u^3 + 48948*u^2 + 54258*u + 23908:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 7) (3*u + 7)=5184*u^6 + 70416*u^5 + 395712*u^4 + 1176984*u^3 + 1953090*u^2 + 1713348*u + 620370:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 7)=5184*u^6 + 66960*u^5 + 356928*u^4 + 1004768*u^3 + 1575298*u^2 + 1304380*u + 445778:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 5)=5184*u^6 + 59472*u^5 + 278832*u^4 + 682656*u^3 + 918458*u^2 + 641948*u + 181322:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 6)=5184*u^6 + 62640*u^5 + 311544*u^4 + 815916*u^3 + 1186060*u^2 + 906772*u + 284620:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 7)=5184*u^6 + 68112*u^5 + 369984*u^4 + 1063080*u^3 + 1703376*u^2 + 1442472*u + 504144:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 6)=5184*u^6 + 64800*u^5 + 334428*u^4 + 911702*u^3 + 1383900*u^2 + 1108230*u + 365452:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=1152*u^5 + 12432*u^4 + 53028*u^3 + 111474*u^2 + 115152*u + 46602:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=3024*u^5 + 33372*u^4 + 146106*u^3 + 316804*u^2 + 339754*u + 143980:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 3)=864*u^5 + 8568*u^4 + 33648*u^3 + 65722*u^2 + 64300*u + 25426:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 4)=2160*u^5 + 21300*u^4 + 82838*u^3 + 159224*u^2 + 151934*u + 57936:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 3)=1728*u^5 + 21120*u^4 + 102044*u^3 + 243626*u^2 + 287384*u + 133986:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 4)=2448*u^5 + 30828*u^4 + 152706*u^3 + 372252*u^2 + 446850*u + 211428:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=3744*u^5 + 39720*u^4 + 167496*u^3 + 351282*u^2 + 366804*u + 152682:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=2160*u^5 + 24084*u^4 + 106974*u^3 + 236636*u^2 + 260702*u + 114404:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 3)=720*u^5 + 8508*u^4 + 40050*u^3 + 93856*u^2 + 109450*u + 50776:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 4)=1728*u^5 + 19728*u^4 + 89976*u^3 + 204920*u^2 + 233000*u + 105752:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=864*u^5 + 9960*u^4 + 45716*u^3 + 104428*u^2 + 118684*u + 53660:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=432*u^5 + 4164*u^4 + 15542*u^3 + 27780*u^2 + 23334*u + 7084:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 4)=2016*u^5 + 21000*u^4 + 86676*u^3 + 177196*u^2 + 179452*u + 72028:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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

def mask : Fin 4  →  ℝ:=![-1,1,1,-1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R1Mask06
