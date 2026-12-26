import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR2

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR2

namespace MathProofs.CorrelationGapBlockMinimumGrid.R2Mask10

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 9*m + 4

def lead (m:ℝ):ℝ := 72*m + 32

def aa (m:ℝ):ℝ := -24*m^4 - 268*m^3 - 168*m^2 + 6*m

def bb (m:ℝ):ℝ := -8*m^3 + 136*m^2 + 62*m - 2

def cc (m:ℝ):ℝ := -32*m^2 - 32*m + 10

def dd (m:ℝ):ℝ := 72*m^2 - 4*m - 16

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (9+u)):=by
  have E:(scale (9+u))=9*u + 85:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (9+u)):=by
  have E:(lead (9+u))=72*u + 680:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (9+u)):=by
  have E:(-cc (9+u))=32*u^2 + 608*u + 2870:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (9+u)):=by
  have E:(dd (9+u))=72*u^2 + 1292*u + 5780:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (9+u)-2*cc (9+u)):=by
  have E:(dd (9+u)-2*cc (9+u))=136*u^2 + 2508*u + 11520:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (9+u)*(3*(9+u)+2)^2-bb (9+u)-2*dd (9+u)*(3*(9+u)+2)):=by
  have E:(lead (9+u)*(3*(9+u)+2)^2-bb (9+u)-2*dd (9+u)*(3*(9+u)+2))=224*u^3 + 6800*u^2 + 68690*u + 230900:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (3*u + 28) (3*u + 28):=by
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 28)=32*u^3 + 752*u^2 + 5686*u + 13590:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_concave (u:ℝ)(hu:0≤ u):0≤ (2*cc (9+u)+dd (9+u)):=by
  have E:(2*cc (9+u)+dd (9+u))=8*u^2 + 76*u + 40:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_zero (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (0):=by
  have E:raw (u + 9) (0) (0) (0)=24*u^4 + 1132*u^3 + 19068*u^2 + 138126*u + 366390:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 9) (u + 7) (u + 7) (u + 7)=576*u^2 + 10908*u + 51320:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 8):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 8)=192*u^2 + 3738*u + 18070:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 10)=126*u + 1190:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 11) (u + 11) (u + 11)=192*u^2 + 4548*u + 25720:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 12):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 12)=72*t^3*u + 680*t^3 + 96*t^2*u^2 + 2580*t^2*u + 15750*t^2 + 480*t*u^2 + 11658*t*u + 67020*t + 576*u^2 + 13698*u + 77670:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (0):=by
  have E:raw (u + 9) (0) (0) (0)=24*u^4 + 1132*u^3 + 19068*u^2 + 138126*u + 366390:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (1) (1):=by
  have E:raw (u + 9) (1) (1) (1)=24*u^4 + 1156*u^3 + 19188*u^2 + 134448*u + 341120:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (2) (2):=by
  have E:raw (u + 9) (2) (2) (2)=24*u^4 + 1180*u^3 + 19068*u^2 + 127098*u + 302470:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (3) (3):=by
  have E:raw (u + 9) (3) (3) (3)=24*u^4 + 1204*u^3 + 18708*u^2 + 116508*u + 254520:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (4) (4):=by
  have E:raw (u + 9) (4) (4) (4)=24*u^4 + 1228*u^3 + 18108*u^2 + 103110*u + 201350:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (5) (5):=by
  have E:raw (u + 9) (5) (5) (5)=24*u^4 + 1252*u^3 + 17268*u^2 + 87336*u + 147040:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 6) (u + 6):=by
  have E:raw (t + u + 9) (u + 6) (u + 6) (u + 6)=24*t^4 + 120*t^3*u + 1276*t^3 + 96*t^2*u^2 + 2628*t^2*u + 16188*t^2 + 672*t*u^2 + 13830*t*u + 69618*t + 1152*u^2 + 21078*u + 95670:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 9) (u + 7) (u + 7) (u + 8)=448*u^2 + 8602*u + 41030:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 9)=128*u^2 + 2504*u + 12160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 11)=64*u^2 + 1468*u + 8120:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 11) (u + 12):=by
  have E:raw (u + 9) (u + 11) (u + 11) (u + 12)=320*u^2 + 7394*u + 41110:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 13):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 13)=72*t^3*u + 680*t^3 + 96*t^2*u^2 + 2652*t^2*u + 16430*t^2 + 544*t*u^2 + 13378*t*u + 77520*t + 768*u^2 + 18192*u + 102880:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (1):=by
  have E:raw (u + 9) (0) (0) (1)=24*u^4 + 1140*u^3 + 19180*u^2 + 138168*u + 363520:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (1) (2):=by
  have E:raw (u + 9) (1) (1) (2)=24*u^4 + 1164*u^3 + 19220*u^2 + 133194*u + 333110:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (2) (3):=by
  have E:raw (u + 9) (2) (2) (3)=24*u^4 + 1188*u^3 + 19020*u^2 + 124692*u + 290680:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (3) (4):=by
  have E:raw (u + 9) (3) (3) (4)=24*u^4 + 1212*u^3 + 18580*u^2 + 113094*u + 240310:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (4) (5):=by
  have E:raw (u + 9) (4) (4) (5)=24*u^4 + 1236*u^3 + 17900*u^2 + 98832*u + 186080:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (5) (6):=by
  have E:raw (u + 9) (5) (5) (6)=24*u^4 + 1260*u^3 + 16980*u^2 + 82338*u + 132070:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 6) (u + 7):=by
  have E:raw (t + u + 9) (u + 6) (u + 6) (u + 7)=24*t^4 + 120*t^3*u + 1284*t^3 + 96*t^2*u^2 + 2572*t^2*u + 15820*t^2 + 608*t*u^2 + 12590*t*u + 64044*t + 960*u^2 + 17844*u + 82360:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 9) (u + 7) (u + 8) (u + 8)=320*u^2 + 6188*u + 29720:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 9)=64*u^2 + 1234*u + 5910:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 11) (u + 11)=128*u^2 + 2918*u + 16070:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 12) (u + 12):=by
  have E:raw (u + 9) (u + 11) (u + 12) (u + 12)=448*u^2 + 10420*u + 58200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 13) (t + u + 13):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 13) (t + u + 13)=72*t^3*u + 680*t^3 + 96*t^2*u^2 + 2724*t^2*u + 17110*t^2 + 608*t*u^2 + 15170*t*u + 88700*t + 960*u^2 + 22938*u + 130470:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (1) (1):=by
  have E:raw (u + 9) (0) (1) (1)=24*u^4 + 1148*u^3 + 19220*u^2 + 136918*u + 354870:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (2) (2):=by
  have E:raw (u + 9) (1) (2) (2)=24*u^4 + 1172*u^3 + 19180*u^2 + 130720*u + 320000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (3) (3):=by
  have E:raw (u + 9) (2) (3) (3)=24*u^4 + 1196*u^3 + 18900*u^2 + 121138*u + 274470:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (4) (4):=by
  have E:raw (u + 9) (3) (4) (4)=24*u^4 + 1220*u^3 + 18380*u^2 + 108604*u + 222360:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (5) (5):=by
  have E:raw (u + 9) (4) (5) (5)=24*u^4 + 1244*u^3 + 17620*u^2 + 93550*u + 167750:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (6) (6):=by
  have E:raw (u + 9) (5) (6) (6)=24*u^4 + 1268*u^3 + 16620*u^2 + 76408*u + 114720:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 7) (u + 7):=by
  have E:raw (t + u + 9) (u + 6) (u + 7) (u + 7)=24*t^4 + 120*t^3*u + 1292*t^3 + 96*t^2*u^2 + 2516*t^2*u + 15380*t^2 + 544*t*u^2 + 11278*t*u + 57610*t + 768*u^2 + 14430*u + 67350:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 28)=32*u^3 + 752*u^2 + 5686*u + 13590:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (3*u + 28) (3*u + 29):=by
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 29)=16*u^3 + 412*u^2 + 3480*u + 9600:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 28) (3*u + 28):=by
  have E:raw (u + 9) (1) (3*u + 28) (3*u + 28)=256*u^3 + 7296*u^2 + 69384*u + 220160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 28) (3*u + 29):=by
  have E:raw (u + 9) (1) (3*u + 28) (3*u + 29)=240*u^3 + 7100*u^2 + 69942*u + 229430:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 29) (3*u + 29):=by
  have E:raw (u + 9) (1) (3*u + 29) (3*u + 29)=224*u^3 + 6832*u^2 + 69280*u + 233600:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 10)=126*u + 1190:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 11)=64*u^2 + 1468*u + 8120:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 11) (u + 11)=128*u^2 + 2918*u + 16070:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 10) (u + 10)=64*u^2 + 1090*u + 4550:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 10) (u + 11)=128*u^2 + 2216*u + 9440:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 11) (u + 11)=192*u^2 + 3306*u + 13990:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 10)=128*u^2 + 2486*u + 11990:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 11)=192*u^2 + 3684*u + 17560:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 8):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 8)=192*u^2 + 3738*u + 18070:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 9)=128*u^2 + 2504*u + 12160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 10)=64*u^2 + 1180*u + 5400:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 11)=128*u^2 + 2342*u + 10630:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 9)=64*u^2 + 1234*u + 5910:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 10) (u + 11)=64*u^2 + 1234*u + 5910:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 11) (u + 11)=128*u^2 + 2504*u + 12160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 9) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 9) (u + 11)=64*u^2 + 1180*u + 5400:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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

def mask : Fin 4  →  ℝ:=![1,-1,1,-1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R2Mask10
