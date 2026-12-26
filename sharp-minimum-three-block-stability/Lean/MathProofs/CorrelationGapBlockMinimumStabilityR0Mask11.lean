import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR0

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR0

namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Mask11

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 36*m^5 + 3*m^4 - 57*m^3 + 9*m^2 + 9*m

def lead (m:ℝ):ℝ := 648*m^4 - 486*m^3 - 270*m^2 + 78*m + 30

def aa (m:ℝ):ℝ := -648*m^7 + 1134*m^6 - 288*m^5 - 30*m^4 - 114*m^3 - 18*m^2 + 36*m

def bb (m:ℝ):ℝ := 216*m^6 - 306*m^5 + 18*m^4 - 10*m^3 + 28*m^2 + 12*m - 6

def cc (m:ℝ):ℝ := -288*m^5 + 312*m^4 + 8*m^3 - 38*m^2 + 12*m - 6

def dd (m:ℝ):ℝ := 504*m^5 - 546*m^4 + 4*m^3 + 86*m^2 - 30*m + 6

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (3+u)):=by
  have E:(scale (3+u))=36*u^5 + 543*u^4 + 3219*u^3 + 9378*u^2 + 13428*u + 7560:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)):=by
  have E:(lead (3+u))=648*u^4 + 7290*u^3 + 30348*u^2 + 55320*u + 37200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (3+u)):=by
  have E:(-cc (3+u))=288*u^5 + 4008*u^4 + 22168*u^3 + 60878*u^2 + 82944*u + 44808:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)):=by
  have E:(dd (3+u))=504*u^5 + 7014*u^4 + 38812*u^3 + 106718*u^2 + 145746*u + 79044:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)-2*cc (3+u)):=by
  have E:(dd (3+u)-2*cc (3+u))=1080*u^5 + 15030*u^4 + 83148*u^3 + 228474*u^2 + 311634*u + 168660:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0)):=by
  have E:(lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0))=2592*u^6 + 45864*u^5 + 335568*u^4 + 1298932*u^3 + 2804138*u^2 + 3199176*u + 1505832:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=0:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (3+u)-dd (3+u)):=by
  have E:(-2*cc (3+u)-dd (3+u))=72*u^5 + 1002*u^4 + 5524*u^3 + 15038*u^2 + 20142*u + 10572:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7)):=by
  have E:(2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7))=144*u^5 + 2004*u^4 + 11048*u^3 + 30076*u^2 + 40284*u + 21144:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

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
  have E:raw (u + 3) (u + 1) (u + 1) (u + 1)=3384*u^5 + 44418*u^4 + 229122*u^3 + 579480*u^2 + 717216*u + 346800:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=360*u^5 + 4926*u^4 + 26490*u^3 + 69834*u^2 + 90066*u + 45348:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=2088*u^5 + 30270*u^4 + 174078*u^3 + 495798*u^2 + 698370*u + 388596:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 5)=6840*u^5 + 102882*u^4 + 611778*u^3 + 1795584*u^2 + 2597664*u + 1479696:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6)=648*t^3*u^4 + 7290*t^3*u^3 + 30348*t^3*u^2 + 55320*t^3*u + 37200*t^3 + 1296*t^2*u^5 + 24516*t^2*u^4 + 172332*t^2*u^3 + 574704*t^2*u^2 + 918954*t^2*u + 566892*t^2 + 8640*t*u^5 + 141624*t*u^4 + 903666*t*u^3 + 2811462*t*u^2 + 4268916*t*u + 2531376*t + 14184*u^5 + 220638*u^4 + 1350402*u^3 + 4062690*u^2 + 6002946*u + 3481380:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u):=by
  have E:raw (t + u + 3) (u) (u) (u)=648*t^7 + 3888*t^6*u + 12474*t^6 + 9072*t^5*u^2 + 64098*t^5*u + 102348*t^5 + 10368*t^4*u^3 + 124362*t^4*u^2 + 437976*t^4*u + 463620*t^4 + 5832*t^3*u^4 + 113238*t^3*u^3 + 678492*t^3*u^2 + 1586562*t^3*u + 1251114*t^3 + 1296*t^2*u^5 + 47412*t^2*u^4 + 461448*t^2*u^3 + 1840446*t^2*u^2 + 3211152*t^2*u + 2009358*t^2 + 6912*t*u^5 + 127584*t*u^4 + 831006*t*u^3 + 2480556*t*u^2 + 3440160*t*u + 1776402*t + 9000*u^5 + 113502*u^4 + 557718*u^3 + 1328094*u^2 + 1522674*u + 666036:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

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
  have E:raw (u + 3) (u + 1) (u + 1) (u + 2)=2232*u^5 + 30114*u^4 + 160322*u^3 + 420532*u^2 + 542952*u + 275760:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=72*u^5 + 1134*u^4 + 6968*u^3 + 20890*u^2 + 30558*u + 17436:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=504*u^5 + 6930*u^4 + 37898*u^3 + 103000*u^2 + 139032*u + 74496:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 5)=3528*u^5 + 51390*u^4 + 296852*u^3 + 848950*u^2 + 1200294*u + 670140:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 6)=9144*u^5 + 138402*u^4 + 827570*u^3 + 2440828*u^2 + 3546264*u + 2027568:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7)=648*t^3*u^4 + 7290*t^3*u^3 + 30348*t^3*u^2 + 55320*t^3*u + 37200*t^3 + 1296*t^2*u^5 + 25164*t^2*u^4 + 179622*t^2*u^3 + 605052*t^2*u^2 + 974274*t^2*u + 604092*t^2 + 9504*t*u^5 + 157968*t*u^4 + 1018554*t*u^3 + 3194598*t*u^2 + 4881552*t*u + 2909304*t + 17352*u^5 + 271854*u^4 + 1673792*u^3 + 5060722*u^2 + 7508862*u + 4369980:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u + 1):=by
  have E:raw (t + u + 3) (u) (u) (u + 1)=648*t^7 + 3888*t^6*u + 12258*t^6 + 9072*t^5*u^2 + 62370*t^5*u + 99054*t^5 + 10368*t^4*u^3 + 119610*t^4*u^2 + 415494*t^4*u + 443040*t^4 + 5832*t^3*u^4 + 107190*t^3*u^3 + 628794*t^3*u^2 + 1470954*t^3*u + 1183976*t^3 + 1296*t^2*u^5 + 43740*t^2*u^4 + 414306*t^2*u^3 + 1647450*t^2*u^2 + 2918058*t^2*u + 1889506*t^2 + 6048*t*u^5 + 108936*t*u^4 + 709518*t*u^3 + 2151102*t*u^2 + 3074852*t*u + 1666494*t + 6984*u^5 + 89982*u^4 + 454220*u^3 + 1119838*u^2 + 1344294*u + 626268:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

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
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=1224*u^5 + 16734*u^4 + 90348*u^3 + 240534*u^2 + 315462*u + 162876:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=1224*u^5 + 17166*u^4 + 95640*u^3 + 264402*u^2 + 362334*u + 196668:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 5) (u + 5)=5112*u^5 + 75378*u^4 + 440322*u^3 + 1272096*u^2 + 1814952*u + 1021440:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 6) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 6) (u + 6)=11592*u^5 + 177438*u^4 + 1071348*u^3 + 3186414*u^2 + 4662918*u + 2682396:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7)=648*t^3*u^4 + 7290*t^3*u^3 + 30348*t^3*u^2 + 55320*t^3*u + 37200*t^3 + 1296*t^2*u^5 + 25812*t^2*u^4 + 186912*t^2*u^3 + 635400*t^2*u^2 + 1029594*t^2*u + 641292*t^2 + 10368*t*u^5 + 174960*t*u^4 + 1140732*t*u^3 + 3608082*t*u^2 + 5549508*t*u + 3324432*t + 20664*u^5 + 327234*u^4 + 2032458*u^3 + 6189444*u^2 + 9238152*u + 5402736:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u + 1) (u + 1):=by
  have E:raw (t + u + 3) (u) (u + 1) (u + 1)=648*t^7 + 3888*t^6*u + 12042*t^6 + 9072*t^5*u^2 + 60642*t^5*u + 95256*t^5 + 10368*t^4*u^3 + 114858*t^4*u^2 + 391140*t^4*u + 415446*t^4 + 5832*t^3*u^4 + 101142*t^3*u^3 + 576648*t^3*u^2 + 1334580*t^3*u + 1078026*t^3 + 1296*t^2*u^5 + 40068*t^2*u^4 + 366012*t^2*u^3 + 1434240*t^2*u^2 + 2538876*t^2*u + 1662936*t^2 + 5184*t*u^5 + 90360*t*u^4 + 581844*t*u^3 + 1765908*t*u^2 + 2551428*t*u + 1410840*t + 5112*u^5 + 66738*u^4 + 342258*u^3 + 860184*u^2 + 1057368*u + 507456:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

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
  have E:raw (u + 3) (0) (3*u + 8) (3*u + 9)=216*u^5 + 3006*u^4 + 16644*u^3 + 45840*u^2 + 62802*u + 34236:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 8)=216*u^5 + 3006*u^4 + 16644*u^3 + 45840*u^2 + 62802*u + 34236:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=0:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 9)=1008*u^5 + 14028*u^4 + 77624*u^3 + 213436*u^2 + 291492*u + 158088:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 8)=2592*u^6 + 43200*u^5 + 297846*u^4 + 1087182*u^3 + 2215578*u^2 + 2389830*u + 1065756:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 9)=2592*u^6 + 44928*u^5 + 321894*u^4 + 1219902*u^3 + 2578482*u^2 + 2881188*u + 1329120:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 8)=2592*u^6 + 42048*u^5 + 281814*u^4 + 998798*u^3 + 1974430*u^2 + 2064360*u + 892008:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 7)=2592*u^6 + 40392*u^5 + 259416*u^4 + 878892*u^3 + 1656912*u^2 + 1648464*u + 676416:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 9)=2592*u^6 + 44280*u^5 + 312228*u^4 + 1163040*u^3 + 2413704*u^2 + 2646144*u + 1197216:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 9) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 9) (3*u + 9)=2592*u^6 + 46152*u^5 + 339576*u^4 + 1321100*u^3 + 2865016*u^2 + 3282120*u + 1550640:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=2088*u^5 + 30270*u^4 + 174078*u^3 + 495798*u^2 + 698370*u + 388596:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 4) (u + 4)=936*u^5 + 12078*u^4 + 61538*u^3 + 154762*u^2 + 192186*u + 94356:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 4)=360*u^5 + 5358*u^4 + 31782*u^3 + 93702*u^2 + 136938*u + 79140:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=360*u^5 + 4926*u^4 + 26490*u^3 + 69834*u^2 + 90066*u + 45348:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=72*u^5 + 1134*u^4 + 6968*u^3 + 20890*u^2 + 30558*u + 17436:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 3) (u + 4)=360*u^5 + 4710*u^4 + 24492*u^3 + 63354*u^2 + 81618*u + 41940:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 4) (u + 4)=1224*u^5 + 15006*u^4 + 71772*u^3 + 166878*u^2 + 187926*u + 81660:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 4)=936*u^5 + 14022*u^4 + 83408*u^3 + 245806*u^2 + 358146*u + 205956:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=1224*u^5 + 16734*u^4 + 90348*u^3 + 240534*u^2 + 315462*u + 162876:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 3)=792*u^5 + 11370*u^4 + 64710*u^3 + 182292*u^2 + 253860*u + 139608:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 4)=792*u^5 + 10506*u^4 + 55422*u^3 + 145464*u^2 + 190092*u + 99000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 3)=504*u^5 + 6930*u^4 + 37898*u^3 + 103000*u^2 + 139032*u + 74496:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=1224*u^5 + 17166*u^4 + 95640*u^3 + 264402*u^2 + 362334*u + 196668:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=504*u^5 + 6930*u^4 + 37898*u^3 + 103000*u^2 + 139032*u + 74496:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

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

def lambdaNum (m:ℝ):ℝ:=84*m^4 - 94*m^3 + 28*m^2 + 12*m - 6
def lambdaDen (m:ℝ):ℝ:=36*m^5 + 3*m^4 - 57*m^3 + 9*m^2 + 9*m
def lambda (m:ℝ):ℝ:=lambdaNum m/lambdaDen m

theorem lambda_num (m:ℝ)(hm:3≤ m):0≤ lambdaNum m:=by
  let u:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaNum m=84*u^4 + 914*u^3 + 3718*u^2 + 6714*u + 4548:=by unfold lambdaNum <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_den (m:ℝ)(hm:3≤ m):0< lambdaDen m:=by
  let u:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaDen m=36*u^5 + 543*u^4 + 3219*u^3 + 9378*u^2 + 13428*u + 7560:=by unfold lambdaDen <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_nn (m:ℝ)(hm:3≤ m):0≤ lambda m:=div_nonneg (lambda_num m hm) (lambda_den m hm).le

def mask : Fin 4  →  ℝ:=![1,-1,1,1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R0Mask11
