import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR2

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR2

namespace MathProofs.CorrelationGapBlockMinimumGrid.R2Mask06

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 9*m^2 + 13*m + 4

def lead (m:ℝ):ℝ := 72*m^2 + 104*m + 32

def aa (m:ℝ):ℝ := -24*m^5 - 238*m^4 - 310*m^3 - 60*m^2 + 44*m + 8

def bb (m:ℝ):ℝ := -8*m^4 + 92*m^3 + 132*m^2 + 28*m - 6

def cc (m:ℝ):ℝ := -32*m^3 - 64*m^2 - 24*m + 6

def dd (m:ℝ):ℝ := 72*m^3 + 86*m^2 + 6*m - 8

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (9+u)):=by
  have E:(scale (9+u))=9*u^2 + 175*u + 850:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (9+u)):=by
  have E:(lead (9+u))=72*u^2 + 1400*u + 6800:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (9+u)):=by
  have E:(-cc (9+u))=32*u^3 + 928*u^2 + 8952*u + 28722:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (9+u)):=by
  have E:(dd (9+u))=72*u^3 + 2030*u^2 + 19050*u + 59500:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (9+u)-2*cc (9+u)):=by
  have E:(dd (9+u)-2*cc (9+u))=136*u^3 + 3886*u^2 + 36954*u + 116944:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (9+u)*(3*(9+u)+2)^2-bb (9+u)-2*dd (9+u)*(3*(9+u)+2)):=by
  have E:(lead (9+u)*(3*(9+u)+2)^2-bb (9+u)-2*dd (9+u)*(3*(9+u)+2))=224*u^4 + 8968*u^3 + 134584*u^2 + 897268*u + 2242282:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (3*u + 28) (3*u + 28):=by
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 28)=32*u^4 + 1108*u^3 + 14250*u^2 + 80522*u + 168228:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_concave (u:ℝ)(hu:0≤ u):0≤ (2*cc (9+u)+dd (9+u)):=by
  have E:(2*cc (9+u)+dd (9+u))=8*u^3 + 174*u^2 + 1146*u + 2056:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_zero (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (0):=by
  have E:raw (u + 9) (0) (0) (0)=24*u^5 + 1318*u^4 + 28318*u^3 + 299058*u^2 + 1557694*u + 3209140:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_raw (m k:ℝ)(hm:9≤ m)(k0:0≤ k)(kh:k≤ 3*m + 1):0≤ raw m 0 k k:=by
  have U:0≤ m-9:=by linarith
  have E:(9:ℝ)+(m-9)=m:=by ring
  have End:=face_end (m-9) U
  have End2:0≤ raw m 0 (3*m + 1) (3*m + 1):=by convert End using 1 <;> congr 1 <;> ring
  have V:0≤ 3*m + 1-k:=by linarith

  have C:=face_concave (m-9) U
  have B:=face_zero (m-9) U
  rw [E] at C
  have B2:0≤ raw m 0 0 0:=by convert B using 1 <;> congr 1 <;> ring
  have hp:0< 3*m + 1:=by linarith
  have Id:(3*m + 1)*raw m 0 k k=((3*m + 1)-k)*raw m 0 0 0+k*raw m 0 (3*m + 1) (3*m + 1)+(3*m + 1)*(2*cc m+dd m)*k*((3*m + 1)-k):=by unfold raw;ring
  apply nonneg_of_mul_nonneg_right _ hp
  rw [Id]
  exact add_nonneg (add_nonneg (mul_nonneg V B2) (mul_nonneg k0 End2)) (mul_nonneg (mul_nonneg (mul_nonneg hp.le C) k0) V)

abbrev excluded := R2Types.excluded

theorem face_nat (m k:ℕ)(hm:9≤ m)(hk:k≤ 3*m+2)(out:¬excluded m (0,k,k)):0≤ raw m 0 k k:=by
  simp only [excluded,R2Types.excluded] at out
  have K:k+1≤ 3*m+2:=by omega
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have KR:(k:ℝ)+1≤ 3*(m:ℝ)+2:=by exact_mod_cast K
  exact face_raw m k M (Nat.cast_nonneg k) (by linarith)

theorem d0_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 7) (u + 7) (u + 7):=by
  have E:raw (u + 9) (u + 7) (u + 7) (u + 7)=576*u^3 + 16326*u^2 + 153786*u + 481296:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 8):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 8)=192*u^3 + 5532*u^2 + 53012*u + 168932:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 10)=108*u^2 + 2100*u + 10200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 11) (u + 11) (u + 11)=192*u^3 + 6342*u^2 + 68762*u + 245432:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 12):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 12)=72*t^3*u^2 + 1400*t^3*u + 6800*t^3 + 96*t^2*u^3 + 3486*t^2*u^2 + 40506*t^2*u + 152466*t^2 + 480*t*u^3 + 16188*t*u^2 + 178380*t*u + 645030*t + 576*u^3 + 19116*u^2 + 208036*u + 744796:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (0):=by
  have E:raw (u + 9) (0) (0) (0)=24*u^5 + 1318*u^4 + 28318*u^3 + 299058*u^2 + 1557694*u + 3209140:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (1) (1):=by
  have E:raw (u + 9) (1) (1) (1)=24*u^5 + 1342*u^4 + 28786*u^3 + 299640*u^2 + 1524504*u + 3047052:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (2) (2):=by
  have E:raw (u + 9) (2) (2) (2)=24*u^5 + 1366*u^4 + 29014*u^3 + 294042*u^2 + 1439126*u + 2741096:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (3) (3):=by
  have E:raw (u + 9) (3) (3) (3)=24*u^5 + 1390*u^4 + 29002*u^3 + 282696*u^2 + 1309960*u + 2332072:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (4) (4):=by
  have E:raw (u + 9) (4) (4) (4)=24*u^5 + 1414*u^4 + 28750*u^3 + 266034*u^2 + 1145406*u + 1860780:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (5) (5):=by
  have E:raw (u + 9) (5) (5) (5)=24*u^5 + 1438*u^4 + 28258*u^3 + 244488*u^2 + 953864*u + 1368020:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 6) (u + 6):=by
  have E:raw (t + u + 9) (u + 6) (u + 6) (u + 6)=24*t^5 + 144*t^4*u + 1462*t^4 + 216*t^3*u^2 + 4996*t^3*u + 27526*t^3 + 96*t^2*u^3 + 4206*t^2*u^2 + 54498*t^2*u + 218490*t^2 + 672*t*u^3 + 21324*t*u^2 + 220356*t*u + 743734*t + 1152*u^3 + 31932*u^2 + 293572*u + 894592:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_nat (m k:ℕ)(hm:9≤ m)(out:¬excluded m (k,k+0,k+0)):0≤ raw m k ((k:ℝ)+0) ((k:ℝ)+0):=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-9:=by linarith
  simp only [excluded,R2Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d0_high ((m:ℝ)-9) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · by_cases HK:k<6
    · interval_cases k

      · have T:=d0_low0 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d0_low1 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d0_low2 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d0_low3 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d0_low4 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d0_low5 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

    · have K:(6:ℝ)≤ k:=by exact_mod_cast (show 6≤ k by omega)

      have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
      have V:0≤ (k:ℝ)-6:=by linarith
      have W:0≤ (m:ℝ)-k-3:=by linarith
      have T:=d0_lowtail ((k:ℝ)-6) ((m:ℝ)-k-3) V W
      convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d0_near0 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+1=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d0_near1 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · omega

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d0_near3 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d0_near4 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

theorem d1_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 7) (u + 7) (u + 8):=by
  have E:raw (u + 9) (u + 7) (u + 7) (u + 8)=448*u^3 + 12830*u^2 + 122178*u + 386808:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 9)=128*u^3 + 3712*u^2 + 35808*u + 114888:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 11)=64*u^3 + 2072*u^2 + 22104*u + 77844:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 11) (u + 12):=by
  have E:raw (u + 9) (u + 11) (u + 11) (u + 12)=320*u^3 + 10414*u^2 + 111570*u + 394320:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 13):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 13)=72*t^3*u^2 + 1400*t^3*u + 6800*t^3 + 96*t^2*u^3 + 3558*t^2*u^2 + 41906*t^2*u + 159266*t^2 + 544*t*u^3 + 18512*t*u^2 + 205384*t*u + 746674*t + 768*u^3 + 25440*u^2 + 276448*u + 988528:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (1):=by
  have E:raw (u + 9) (0) (0) (1)=24*u^5 + 1326*u^4 + 28546*u^3 + 301258*u^2 + 1565214*u + 3212344:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (1) (2):=by
  have E:raw (u + 9) (1) (1) (2)=24*u^5 + 1350*u^4 + 28934*u^3 + 299708*u^2 + 1513228*u + 2995500:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (2) (3):=by
  have E:raw (u + 9) (2) (2) (3)=24*u^5 + 1374*u^4 + 29082*u^3 + 292122*u^2 + 1411854*u + 2648388:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (3) (4):=by
  have E:raw (u + 9) (3) (3) (4)=24*u^5 + 1398*u^4 + 28990*u^3 + 278932*u^2 + 1269492*u + 2211808:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (4) (5):=by
  have E:raw (u + 9) (4) (4) (5)=24*u^5 + 1422*u^4 + 28658*u^3 + 260570*u^2 + 1094542*u + 1726560:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (5) (6):=by
  have E:raw (u + 9) (5) (5) (6)=24*u^5 + 1446*u^4 + 28086*u^3 + 237468*u^2 + 895404*u + 1233444:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 6) (u + 7):=by
  have E:raw (t + u + 9) (u + 6) (u + 6) (u + 7)=24*t^5 + 144*t^4*u + 1470*t^4 + 216*t^3*u^2 + 4948*t^3*u + 27274*t^3 + 96*t^2*u^3 + 4086*t^2*u^2 + 52402*t^2*u + 210058*t^2 + 608*t*u^3 + 19288*t*u^2 + 200096*t*u + 680478*t + 960*u^3 + 26904*u^2 + 250360*u + 773260:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_nat (m k:ℕ)(hm:9≤ m)(out:¬excluded m (k,k+0,k+1)):0≤ raw m k ((k:ℝ)+0) ((k:ℝ)+1):=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-9:=by linarith
  simp only [excluded,R2Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d1_high ((m:ℝ)-9) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · by_cases HK:k<6
    · interval_cases k

      · have T:=d1_low0 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d1_low1 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d1_low2 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d1_low3 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d1_low4 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d1_low5 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

    · have K:(6:ℝ)≤ k:=by exact_mod_cast (show 6≤ k by omega)

      have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
      have V:0≤ (k:ℝ)-6:=by linarith
      have W:0≤ (m:ℝ)-k-3:=by linarith
      have T:=d1_lowtail ((k:ℝ)-6) ((m:ℝ)-k-3) V W
      convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d1_near0 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+1=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d1_near1 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · omega

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d1_near3 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d1_near4 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

theorem d2_near0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 7) (u + 8) (u + 8):=by
  have E:raw (u + 9) (u + 7) (u + 8) (u + 8)=320*u^3 + 9208*u^2 + 88120*u + 280420:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 9)=64*u^3 + 1838*u^2 + 17554*u + 55744:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 11) (u + 11)=128*u^3 + 4126*u^2 + 43858*u + 153988:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 12) (u + 12):=by
  have E:raw (u + 9) (u + 11) (u + 12) (u + 12)=448*u^3 + 14648*u^2 + 157528*u + 558508:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 13) (t + u + 13):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 13) (t + u + 13)=72*t^3*u^2 + 1400*t^3*u + 6800*t^3 + 96*t^2*u^3 + 3630*t^2*u^2 + 43306*t^2*u + 166066*t^2 + 608*t*u^3 + 20908*t*u^2 + 233788*t*u + 855118*t + 960*u^3 + 31998*u^2 + 349410*u + 1254360:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (1) (1):=by
  have E:raw (u + 9) (0) (1) (1)=24*u^5 + 1334*u^4 + 28702*u^3 + 301428*u^2 + 1553684*u + 3156048:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (2) (2):=by
  have E:raw (u + 9) (1) (2) (2)=24*u^5 + 1358*u^4 + 29010*u^3 + 297818*u^2 + 1484302*u + 2891248:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (3) (3):=by
  have E:raw (u + 9) (2) (3) (3)=24*u^5 + 1382*u^4 + 29078*u^3 + 288316*u^2 + 1368332*u + 2509780:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (4) (4):=by
  have E:raw (u + 9) (3) (4) (4)=24*u^5 + 1406*u^4 + 28906*u^3 + 273354*u^2 + 1214174*u + 2052444:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (5) (5):=by
  have E:raw (u + 9) (4) (5) (5)=24*u^5 + 1430*u^4 + 28494*u^3 + 253364*u^2 + 1030228*u + 1560040:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (6) (6):=by
  have E:raw (u + 9) (5) (6) (6)=24*u^5 + 1454*u^4 + 27842*u^3 + 228778*u^2 + 824894*u + 1073368:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 7) (u + 7):=by
  have E:raw (t + u + 9) (u + 6) (u + 7) (u + 7)=24*t^5 + 144*t^4*u + 1478*t^4 + 216*t^3*u^2 + 4900*t^3*u + 26950*t^3 + 96*t^2*u^3 + 3966*t^2*u^2 + 50162*t^2*u + 200028*t^2 + 544*t*u^3 + 17180*t*u^2 + 178040*t*u + 606572*t + 768*u^3 + 21678*u^2 + 203298*u + 633228:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_nat (m k:ℕ)(hm:9≤ m)(out:¬excluded m (k,k+1,k+1)):0≤ raw m k ((k:ℝ)+1) ((k:ℝ)+1):=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-9:=by linarith
  simp only [excluded,R2Types.excluded] at out
  by_cases H:m+3≤ k
  · have K:(m:ℝ)+3≤ k:=by exact_mod_cast H
    have V:0≤ (k:ℝ)-m-3:=by linarith
    have T:=d2_high ((m:ℝ)-9) ((k:ℝ)-m-3) U V
    convert T using 1 <;> congr 1 <;> linarith
  by_cases H':k+3≤ m

  · by_cases HK:k<6
    · interval_cases k

      · have T:=d2_low0 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d2_low1 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d2_low2 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d2_low3 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d2_low4 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

      · have T:=d2_low5 ((m:ℝ)-9) U
        convert T using 1 <;> congr 1 <;> norm_num <;> linarith

    · have K:(6:ℝ)≤ k:=by exact_mod_cast (show 6≤ k by omega)

      have KR:(k:ℝ)+3≤ m:=by exact_mod_cast H'
      have V:0≤ (k:ℝ)-6:=by linarith
      have W:0≤ (m:ℝ)-k-3:=by linarith
      have T:=d2_lowtail ((k:ℝ)-6) ((m:ℝ)-k-3) V W
      convert T using 1 <;> congr 1 <;> linarith

  · have E:(k + 2 = 1*m + 0) ∨ (k + 1 = 1*m + 0) ∨ (k + 0 = 1*m + 0) ∨ (k + 0 = 1*m + 1) ∨ (k + 0 = 1*m + 2):=by omega

    rcases E with E|E|E|E|E

    · have KR:(k:ℝ)+2=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d2_near0 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+1=1*(m:ℝ)+0:=by exact_mod_cast E
      have T:=d2_near1 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · omega

    · have KR:(k:ℝ)+0=1*(m:ℝ)+1:=by exact_mod_cast E
      have T:=d2_near3 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

    · have KR:(k:ℝ)+0=1*(m:ℝ)+2:=by exact_mod_cast E
      have T:=d2_near4 ((m:ℝ)-9) U
      convert T using 1 <;> congr 1 <;> linarith

theorem diag_nat (m x y z:ℕ)(hm:9≤ m)(xy:x≤ y)(yz:y≤ z)(close:z≤ x+1)(out:¬excluded m (x,y,z)):0≤ raw m x y z:=by
  have E:(y=x∧z=x)∨(y=x∧z=x+1)∨(y=x+1∧z=x+1):=by omega
  rcases E with ⟨H1,H2⟩|⟨H1,H2⟩|⟨H1,H2⟩
  · rw [H1,H2] at out ⊢
    simpa using d0_nat m x hm (by simpa using out)
  · rw [H1,H2] at out ⊢
    simpa using d1_nat m x hm (by simpa using out)
  · rw [H1,H2] at out ⊢
    simpa using d2_nat m x hm (by simpa using out)

theorem neighbor0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (3*u + 28) (3*u + 28):=by
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 28)=32*u^4 + 1108*u^3 + 14250*u^2 + 80522*u + 168228:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (3*u + 28) (3*u + 29):=by
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 29)=16*u^4 + 590*u^3 + 8140*u^2 + 49786*u + 113864:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 28) (3*u + 28):=by
  have E:raw (u + 9) (1) (3*u + 28) (3*u + 28)=256*u^4 + 9820*u^3 + 141318*u^2 + 904242*u + 2170632:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 28) (3*u + 29):=by
  have E:raw (u + 9) (1) (3*u + 28) (3*u + 29)=240*u^4 + 9446*u^3 + 139394*u^2 + 914056*u + 2247168:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 29) (3*u + 29):=by
  have E:raw (u + 9) (1) (3*u + 29) (3*u + 29)=224*u^4 + 9000*u^3 + 135512*u^2 + 906220*u + 2271004:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 10)=108*u^2 + 2100*u + 10200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 11)=64*u^3 + 2072*u^2 + 22104*u + 77844:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 11) (u + 11)=128*u^3 + 4126*u^2 + 43858*u + 153988:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 10) (u + 10)=64*u^3 + 1748*u^2 + 15804*u + 47244:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 10) (u + 11)=128*u^3 + 3532*u^2 + 32308*u + 97888:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 11) (u + 11)=192*u^3 + 5262*u^2 + 47762*u + 143432:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 10)=128*u^3 + 3748*u^2 + 36508*u + 118288:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 11)=192*u^3 + 5640*u^2 + 55112*u + 179132:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 8):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 8)=192*u^3 + 5532*u^2 + 53012*u + 168932:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 9)=128*u^3 + 3712*u^2 + 35808*u + 114888:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 10)=64*u^3 + 1820*u^2 + 17204*u + 54044:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 11)=128*u^3 + 3658*u^2 + 34758*u + 109788:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 9)=64*u^3 + 1838*u^2 + 17554*u + 55744:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 10) (u + 11)=64*u^3 + 1874*u^2 + 18254*u + 59144:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 11) (u + 11)=128*u^3 + 3766*u^2 + 36858*u + 119988:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 9) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 9) (u + 11)=64*u^3 + 1838*u^2 + 17554*u + 55744:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor_nat (m x y z i j k:ℕ)(hm:9≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+2)(out:¬excluded m (x,y,z))(e:excluded m (i,j,k))
    (xi:x≤ i+1)(ix:i≤ x+1)(yj:y≤ j+1)(jy:j≤ y+1)(zk:z≤ k+1)(kz:k≤ z+1):0≤ raw m x y z:=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-9:=by linarith
  have Q:=R2Types.neighbor_type m x y z i j k hm xy yz zL out e xi ix yj jy zk kz
  unfold R2Types.neighborTypes at Q

  rcases Q with ⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩|⟨X,Y,Z⟩

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor0 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor1 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor2 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor3 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 0*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 3*(m:ℝ) + 2:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 3*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor4 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor5 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor6 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor7 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor8 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor9 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor10 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor11 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor12 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor13 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor14 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Z

    have T:=neighbor15 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor16 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 1 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Z

    have T:=neighbor17 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 1:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor18 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor19 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

  · have XR:(x:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast X

    have YR:(y:ℝ) + 0 = 1*(m:ℝ) + 0:=by exact_mod_cast Y

    have ZR:(z:ℝ) + 0 = 1*(m:ℝ) + 2:=by exact_mod_cast Z

    have T:=neighbor20 ((m:ℝ)-9) U
    convert T using 1 <;> congr 1 <;> linarith

theorem all_raw (m x y z:ℕ)(hm:9≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+2)(out:¬excluded m (x,y,z)):0≤ raw m x y z:=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-9:=by linarith
  have E:(9:ℝ)+((m:ℝ)-9)=m:=by ring
  have A:=lead_pos ((m:ℝ)-9) U
  have C:=cc_nonpos ((m:ℝ)-9) U
  have D:=dd_pos ((m:ℝ)-9) U
  have T:=threshold_pos ((m:ℝ)-9) U
  have B:=end_pos ((m:ℝ)-9) U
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
  have ep:0<((3*m+2:ℕ):ℝ)^2-b-2*d*(3*m+2:ℕ):=by
    apply pos_of_mul_pos_right _ A.le
    push_cast
    have V:lead m*((3*(m:ℝ)+2)^2-b-2*d*(3*(m:ℝ)+2))=lead m*(3*(m:ℝ)+2)^2-bb m-2*dd m*(3*(m:ℝ)+2):=by dsimp [b,d];field_simp [A.ne'] <;> ring
    rw [V]
    exact B
  have H:=excluded_grid_reduction (3*m+2) a b c d (excluded m) cn dp tp ep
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

theorem lambda_num (m:ℝ)(hm:9≤ m):0≤ lambdaNum m:=by
  let u:=m-9
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaNum m=0:=by unfold lambdaNum <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_den (m:ℝ)(hm:9≤ m):0< lambdaDen m:=by
  let u:=m-9
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaDen m=1:=by unfold lambdaDen <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_nn (m:ℝ)(hm:9≤ m):0≤ lambda m:=div_nonneg (lambda_num m hm) (lambda_den m hm).le

def mask : Fin 4  →  ℝ:=![-1,1,1,-1]

theorem raw_formula (m x y z:ℝ)(hm:9≤ m):
    raw m x y z=scale m*(R2Coord.hcoef m*residual (R2.a m) (R2.b m) (R2.c m) (R2.d m) x y z-1-
      (∑i:Fin 4,mask i*R2Coord.alpha m x y z i)+lambda m*R2Coord.alpha m x y z 0):=by
  have M:2≤ m:=by linarith
  have D: R2Coord.coordDen m≠ 0:=(R2Coord.coordDen_pos m M).ne'
  have H: R2Coord.hd m≠ 0:=(R2Coord.hd_pos m M).ne'
  have L: lambdaDen m≠ 0:=(lambda_den m hm).ne'
  have R: R2.den m≠ 0:=(R2.den_pos m M).ne'
  simp only [raw,lead,aa,bb,cc,dd,scale,R2Coord.hcoef,R2Coord.hn,R2Coord.alpha,R2Coord.coordNum,
    residual,R2.a,R2.b,R2.c,R2.d,R2.an,R2.bn,R2.cn,R2.dn,
    mask,lambda,lambdaNum,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  simp
  field_simp [D,H,L,R]
  simp only [R2Coord.coordDen,R2Coord.hd,lambdaDen,R2.den]
  ring

theorem signed_bound (m x y z:ℕ)(hm:9≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+2)(out:¬excluded m (x,y,z)):
    1+∑i:Fin 4,mask i*R2Coord.alpha m x y z i ≤
      R2Coord.hcoef m*residual (R2.a m) (R2.b m) (R2.c m) (R2.d m) x y z+lambda m*R2Coord.alpha m x y z 0:=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have U:0≤ (m:ℝ)-9:=by linarith
  have E:(9:ℝ)+((m:ℝ)-9)=m:=by ring
  have P:=scale_pos ((m:ℝ)-9) U
  rw [E] at P
  have A:=all_raw m x y z hm xy yz zL out
  rw [raw_formula m x y z M] at A
  have B:=nonneg_of_mul_nonneg_right A P
  linarith only [B]
#print axioms signed_bound
end
end MathProofs.CorrelationGapBlockMinimumGrid.R2Mask06
