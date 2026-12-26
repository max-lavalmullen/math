import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR1

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR1

namespace MathProofs.CorrelationGapBlockMinimumGrid.R1Mask11

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 24*m^5 - 14*m^4 - 25*m^3 + 3*m

def lead (m:ℝ):ℝ := 432*m^4 + 324*m^3 - 66*m^2 - 48*m + 6

def aa (m:ℝ):ℝ := -432*m^7 - 900*m^6 - 318*m^5 - 28*m^4 - 56*m^3 + 6*m

def bb (m:ℝ):ℝ := 144*m^6 + 300*m^5 + 58*m^4 - 24*m^3 + 10*m^2

def cc (m:ℝ):ℝ := -192*m^5 - 208*m^4 - 40*m^3 + 8*m^2

def dd (m:ℝ):ℝ := 336*m^5 + 316*m^4 + 82*m^3 - 6*m

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (2+u)):=by
  have E:(scale (2+u))=24*u^5 + 226*u^4 + 823*u^3 + 1434*u^2 + 1175*u + 350:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)):=by
  have E:(lead (2+u))=432*u^4 + 3780*u^3 + 12246*u^2 + 17400*u + 9150:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (2+u)):=by
  have E:(-cc (2+u))=192*u^5 + 2128*u^4 + 9384*u^3 + 20584*u^2 + 22464*u + 9760:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)):=by
  have E:(dd (2+u))=336*u^5 + 3676*u^4 + 16050*u^3 + 34956*u^2 + 37970*u + 16452:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)-2*cc (2+u)):=by
  have E:(dd (2+u)-2*cc (2+u))=720*u^5 + 7932*u^4 + 34818*u^3 + 76124*u^2 + 82898*u + 35972:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1)):=by
  have E:(lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1))=1728*u^6 + 23376*u^5 + 130680*u^4 + 386236*u^3 + 636182*u^2 + 553352*u + 198430:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=256*u^4 + 2144*u^3 + 6688*u^2 + 9216*u + 4736:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (2+u)-dd (2+u)):=by
  have E:(-2*cc (2+u)-dd (2+u))=48*u^5 + 580*u^4 + 2718*u^3 + 6212*u^2 + 6958*u + 3068:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5)):=by
  have E:(2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5))=96*u^5 + 1288*u^4 + 6508*u^3 + 15768*u^2 + 18524*u + 8504:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u) (u)=4560*u^5 + 46012*u^4 + 182098*u^3 + 352908*u^2 + 334562*u + 123956:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=1392*u^5 + 14788*u^4 + 62146*u^3 + 129198*u^2 + 132974*u + 54254:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=240*u^5 + 2884*u^4 + 13402*u^3 + 30186*u^2 + 32990*u + 13994:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 4)=2256*u^5 + 27388*u^4 + 129970*u^3 + 301836*u^2 + 343394*u + 153236:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5)=432*t^3*u^4 + 3780*t^3*u^3 + 12246*t^3*u^2 + 17400*t^3*u + 9150*t^3 + 864*t^2*u^5 + 13176*t^2*u^4 + 73440*t^2*u^3 + 192774*t^2*u^2 + 241932*t^2*u + 117174*t^2 + 4608*t*u^5 + 61008*t*u^4 + 310428*t*u^3 + 764250*t*u^2 + 914400*t*u + 426714*t + 6000*u^5 + 75652*u^4 + 370738*u^3 + 885558*u^2 + 1033262*u + 471926:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u - 1):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u - 1)=432*t^7 + 2592*t^6*u + 7380*t^6 + 6048*t^5*u^2 + 39060*t^5*u + 53058*t^5 + 6912*t^4*u^3 + 78660*t^4*u^2 + 240780*t^4*u + 208186*t^4 + 3888*t^3*u^4 + 75420*t^3*u^3 + 401202*t^3*u^2 + 777640*t^3*u + 481582*t^3 + 864*t^2*u^5 + 34200*t^2*u^4 + 301752*t^2*u^3 + 1003950*t^2*u^2 + 1388262*t^2*u + 656844*t^2 + 5760*t*u^5 + 97728*t*u^4 + 525124*t*u^3 + 1233060*t*u^2 + 1299156*t*u + 489188*t + 9456*u^5 + 90628*u^4 + 335530*u^3 + 594786*u^2 + 498014*u + 153506:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u) (u + 1)=3408*u^5 + 35356*u^4 + 144658*u^3 + 291812*u^2 + 290386*u + 114124:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=816*u^5 + 9028*u^4 + 39646*u^3 + 86404*u^2 + 93486*u + 40188:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=816*u^5 + 9508*u^4 + 43462*u^3 + 97472*u^2 + 107278*u + 46360:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 5)=3408*u^5 + 41500*u^4 + 197650*u^3 + 460900*u^2 + 526770*u + 236268:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6)=432*t^3*u^4 + 3780*t^3*u^3 + 12246*t^3*u^2 + 17400*t^3*u + 9150*t^3 + 864*t^2*u^5 + 13608*t^2*u^4 + 77220*t^2*u^3 + 205020*t^2*u^2 + 259332*t^2*u + 126324*t^2 + 5184*t*u^5 + 69792*t*u^4 + 359388*t*u^3 + 892766*t*u^2 + 1075688*t*u + 504830*t + 7728*u^5 + 98116*u^4 + 483598*u^3 + 1160892*u^2 + 1360526*u + 623924:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u)=432*t^7 + 2592*t^6*u + 7236*t^6 + 6048*t^5*u^2 + 37908*t^5*u + 51510*t^5 + 6912*t^4*u^3 + 75492*t^4*u^2 + 229080*t^4*u + 202144*t^4 + 3888*t^3*u^4 + 71388*t^3*u^3 + 373662*t^3*u^2 + 732580*t^3*u + 472598*t^3 + 864*t^2*u^5 + 31752*t^2*u^4 + 273852*t^2*u^3 + 917268*t^2*u^2 + 1308074*t^2*u + 658600*t^2 + 5184*t*u^5 + 85488*t*u^4 + 462772*t*u^3 + 1117036*t*u^2 + 1236856*t*u + 506808*t + 7728*u^5 + 75940*u^4 + 290710*u^3 + 539880*u^2 + 483950*u + 166208:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u + 1) (u + 1)=2352*u^5 + 24804*u^4 + 103414*u^3 + 213160*u^2 + 217390*u + 87840:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=336*u^5 + 3804*u^4 + 17122*u^3 + 38300*u^2 + 42578*u + 18820:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=48*u^5 + 516*u^4 + 2110*u^3 + 4068*u^2 + 3630*u + 1148:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 4) (u + 4)=1488*u^5 + 17532*u^4 + 81058*u^3 + 183940*u^2 + 204946*u + 89724:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 5) (u + 5)=4656*u^5 + 57444*u^4 + 276646*u^3 + 651392*u^2 + 750926*u + 339448:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6)=432*t^3*u^4 + 3780*t^3*u^3 + 12246*t^3*u^2 + 17400*t^3*u + 9150*t^3 + 864*t^2*u^5 + 14040*t^2*u^4 + 81000*t^2*u^3 + 217266*t^2*u^2 + 276732*t^2*u + 135474*t^2 + 5760*t*u^5 + 79008*t*u^4 + 412128*t*u^3 + 1033528*t*u^2 + 1254376*t*u + 592096*t + 9552*u^5 + 122844*u^4 + 611554*u^3 + 1479900*u^2 + 1745970*u + 805220:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u) (u):=by
  have E:raw (t + u + 2) (u - 1) (u) (u)=432*t^7 + 2592*t^6*u + 7092*t^6 + 6048*t^5*u^2 + 36756*t^5*u + 49626*t^5 + 6912*t^4*u^3 + 72324*t^4*u^2 + 216132*t^4*u + 191994*t^4 + 3888*t^3*u^4 + 67356*t^3*u^3 + 344490*t^3*u^2 + 674868*t^3*u + 443784*t^3 + 864*t^2*u^5 + 29304*t^2*u^4 + 245184*t^2*u^3 + 817278*t^2*u^2 + 1180642*t^2*u + 613154*t^2 + 4608*t*u^5 + 73296*t*u^4 + 395328*t*u^3 + 966014*t*u^2 + 1097552*t*u + 469058*t + 6096*u^5 + 60924*u^4 + 238306*u^3 + 455172*u^2 + 423666*u + 153308:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 7)=672*u^5 + 7480*u^4 + 33172*u^3 + 73256*u^2 + 80548*u + 35272:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=256*u^4 + 2144*u^3 + 6688*u^2 + 9216*u + 4736:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 6)=144*u^5 + 1740*u^4 + 8274*u^3 + 19388*u^2 + 22418*u + 10244:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (0) (3*u + 6) (3*u + 7)=144*u^5 + 1612*u^4 + 7202*u^3 + 16044*u^2 + 17810*u + 7876:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 7) (3*u + 7)=1728*u^6 + 23568*u^5 + 132808*u^4 + 395620*u^3 + 656766*u^2 + 575816*u + 208190:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 7)=1728*u^6 + 22320*u^5 + 118912*u^4 + 334496*u^3 + 524090*u^2 + 433804*u + 148266:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 5)=1728*u^6 + 19728*u^5 + 92040*u^4 + 224292*u^3 + 300574*u^2 + 209512*u + 59134:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 6)=1728*u^6 + 20832*u^5 + 103348*u^4 + 270010*u^3 + 391748*u^2 + 299194*u + 93940:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 7)=1728*u^6 + 22752*u^5 + 123732*u^4 + 355674*u^3 + 569844*u^2 + 482346*u + 168468:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 6)=1728*u^6 + 21600*u^5 + 111412*u^4 + 303458*u^3 + 460212*u^2 + 368306*u + 121444:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=240*u^5 + 2884*u^4 + 13402*u^3 + 30186*u^2 + 32990*u + 13994:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=816*u^5 + 9508*u^4 + 43462*u^3 + 97472*u^2 + 107278*u + 46360:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 3)=240*u^5 + 2404*u^4 + 9586*u^3 + 19118*u^2 + 19198*u + 7822:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 4)=624*u^5 + 6228*u^4 + 24574*u^3 + 48040*u^2 + 46726*u + 18192:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 3)=624*u^5 + 7524*u^4 + 35914*u^3 + 84778*u^2 + 98926*u + 45642:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 4)=816*u^5 + 10276*u^4 + 50950*u^3 + 124320*u^2 + 149294*u + 70616:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=1392*u^5 + 14788*u^4 + 62146*u^3 + 129198*u^2 + 132974*u + 54254:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=816*u^5 + 9028*u^4 + 39646*u^3 + 86404*u^2 + 93486*u + 40188:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 3)=240*u^5 + 2836*u^4 + 13366*u^3 + 31364*u^2 + 36598*u + 16972:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 4)=528*u^5 + 6124*u^4 + 28378*u^3 + 65596*u^2 + 75546*u + 34644:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=336*u^5 + 3804*u^4 + 17122*u^3 + 38300*u^2 + 42578*u + 18820:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=48*u^5 + 516*u^4 + 2110*u^3 + 4068*u^2 + 3630*u + 1148:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 4)=528*u^5 + 5740*u^4 + 24634*u^3 + 52172*u^2 + 54538*u + 22516:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 2) (u + 4)=336*u^5 + 3804*u^4 + 17122*u^3 + 38300*u^2 + 42578*u + 18820:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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

def mask : Fin 4  →  ℝ:=![1,-1,1,1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R1Mask11
