import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR0

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR0

namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Mask13

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 72*m^5 + 42*m^4 - 75*m^3 + 9*m

def lead (m:ℝ):ℝ := 1296*m^4 - 324*m^3 - 378*m^2 + 48*m + 30

def aa (m:ℝ):ℝ := -1296*m^7 + 1404*m^6 - 432*m^5 + 312*m^4 - 198*m^3 + 18*m

def bb (m:ℝ):ℝ := 432*m^6 - 396*m^5 + 138*m^4 - 62*m^3 + 8*m^2

def cc (m:ℝ):ℝ := -576*m^5 + 288*m^4 + 44*m^3 + 14*m^2 - 18*m

def dd (m:ℝ):ℝ := 1008*m^5 - 468*m^4 - 116*m^3 - 12*m^2 + 36*m

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (3+u)):=by
  have E:(scale (3+u))=72*u^5 + 1122*u^4 + 6909*u^3 + 21033*u^2 + 31680*u + 18900:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)):=by
  have E:(lead (3+u))=1296*u^4 + 15228*u^3 + 66690*u^2 + 129000*u + 93000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (3+u)):=by
  have E:(-cc (3+u))=576*u^5 + 8352*u^4 + 48340*u^3 + 139558*u^2 + 200922*u + 115380:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)):=by
  have E:(dd (3+u))=1008*u^5 + 14652*u^4 + 84988*u^3 + 245832*u^2 + 354528*u + 203904:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)-2*cc (3+u)):=by
  have E:(dd (3+u)-2*cc (3+u))=2160*u^5 + 31356*u^4 + 181668*u^3 + 524948*u^2 + 756372*u + 434664:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0)):=by
  have E:(lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0))=5184*u^6 + 93600*u^5 + 701316*u^4 + 2791718*u^3 + 6227884*u^2 + 7383318*u + 3634452:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=144*u^5 + 1860*u^4 + 9566*u^3 + 24502*u^2 + 31272*u + 15912:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (3+u)-dd (3+u)):=by
  have E:(-2*cc (3+u)-dd (3+u))=144*u^5 + 2052*u^4 + 11692*u^3 + 33284*u^2 + 47316*u + 26856:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7)):=by
  have E:(2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7))=432*u^5 + 6156*u^4 + 35076*u^3 + 99852*u^2 + 141948*u + 80568:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 3) (u + 1) (u + 1) (u + 1)=7632*u^5 + 104532*u^4 + 565938*u^3 + 1513014*u^2 + 1995996*u + 1038432:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=1152*u^5 + 16584*u^4 + 94566*u^3 + 267156*u^2 + 374136*u + 207888:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=3744*u^5 + 55824*u^4 + 332154*u^3 + 985488*u^2 + 1457508*u + 859368:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 5)=12816*u^5 + 198564*u^4 + 1223850*u^3 + 3749958*u^2 + 5710740*u + 3457392:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 50112*t^2*u^4 + 364230*t^2*u^3 + 1268598*t^2*u^2 + 2140182*t^2*u + 1408428*t^2 + 16848*t*u^5 + 284004*t*u^4 + 1877790*t*u^3 + 6103434*t*u^2 + 9770778*t*u + 6172308*t + 27072*u^5 + 433752*u^4 + 2752638*u^3 + 8651484*u^2 + 13470336*u + 8314272:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u):=by
  have E:raw (t + u + 3) (u) (u) (u)=1296*t^7 + 7776*t^6*u + 25812*t^6 + 18144*t^5*u^2 + 132732*t^5*u + 220104*t^5 + 20736*t^4*u^3 + 257580*t^4*u^2 + 942966*t^4*u + 1041348*t^4 + 11664*t^3*u^4 + 234468*t^3*u^3 + 1460880*t^3*u^2 + 3567690*t^3*u + 2951334*t^3 + 2592*t^2*u^5 + 98064*t^2*u^4 + 992574*t^2*u^3 + 4136160*t^2*u^2 + 7579416*t^2*u + 5009202*t^2 + 14256*t*u^5 + 273852*t*u^4 + 1863642*t*u^3 + 5844012*t*u^2 + 8570142*t*u + 4713048*t + 19296*u^5 + 253824*u^4 + 1308930*u^3 + 3295368*u^2 + 4028220*u + 1895832:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 3) (u + 1) (u + 1) (u + 2)=5184*u^5 + 72912*u^4 + 406808*u^3 + 1125640*u^2 + 1544904*u + 841488:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=432*u^5 + 6708*u^4 + 41204*u^3 + 125304*u^2 + 188832*u + 112896:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=864*u^5 + 12216*u^4 + 69044*u^3 + 194984*u^2 + 275124*u + 155160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 5)=6480*u^5 + 97212*u^4 + 581696*u^3 + 1734820*u^2 + 2577780*u + 1526280:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 6)=17280*u^5 + 269472*u^4 + 1670528*u^3 + 5144952*u^2 + 7870800*u + 4784256:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 51408*t^2*u^4 + 379458*t^2*u^3 + 1335288*t^2*u^2 + 2269182*t^2*u + 1501428*t^2 + 18576*t*u^5 + 317412*t*u^4 + 2120610*t*u^3 + 6949166*t*u^2 + 11197566*t*u + 7111260*t + 33264*u^5 + 536772*u^4 + 3426908*u^3 + 10825520*u^2 + 16928184*u + 10487088:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u + 1):=by
  have E:raw (t + u + 3) (u) (u) (u + 1)=1296*t^7 + 7776*t^6*u + 25380*t^6 + 18144*t^5*u^2 + 129276*t^5*u + 213300*t^5 + 20736*t^4*u^3 + 248076*t^4*u^2 + 896346*t^4*u + 997182*t^4 + 11664*t^3*u^4 + 222372*t^3*u^3 + 1357668*t^3*u^2 + 3317730*t^3*u + 2800440*t^3 + 2592*t^2*u^5 + 90720*t^2*u^4 + 894618*t^2*u^3 + 3717966*t^2*u^2 + 6914186*t^2*u + 4723898*t^2 + 12528*t*u^5 + 235116*t*u^4 + 1600470*t*u^3 + 5095234*t*u^2 + 7692322*t*u + 4431216*t + 15120*u^5 + 203052*u^4 + 1074488*u^3 + 2795852*u^2 + 3569340*u + 1782936:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=3024*u^5 + 43164*u^4 + 244608*u^3 + 688124*u^2 + 961284*u + 533640:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=2160*u^5 + 31140*u^4 + 179292*u^3 + 515272*u^2 + 739080*u + 423216:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 5) (u + 5)=9504*u^5 + 144360*u^4 + 873852*u^3 + 2634080*u^2 + 3952524*u + 2361288:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 6) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 6) (u + 6)=22032*u^5 + 347436*u^4 + 2175048*u^3 + 6756564*u^2 + 10414332*u + 6372216:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 52704*t^2*u^4 + 394686*t^2*u^3 + 1401978*t^2*u^2 + 2398182*t^2*u + 1594428*t^2 + 20304*t*u^5 + 352116*t*u^4 + 2378658*t*u^3 + 7861588*t*u^2 + 12753354*t*u + 8143212*t + 39744*u^5 + 648144*u^4 + 4174248*u^3 + 13282864*u^2 + 20898504*u + 13014000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u + 1) (u + 1):=by
  have E:raw (t + u + 3) (u) (u + 1) (u + 1)=1296*t^7 + 7776*t^6*u + 24948*t^6 + 18144*t^5*u^2 + 125820*t^5*u + 205488*t^5 + 20736*t^4*u^3 + 238572*t^4*u^2 + 845982*t^4*u + 938364*t^4 + 11664*t^3*u^4 + 210276*t^3*u^3 + 1249560*t^3*u^2 + 3024390*t^3*u + 2564558*t^3 + 2592*t^2*u^5 + 83376*t^2*u^4 + 794358*t^2*u^3 + 3257544*t^2*u^2 + 6060682*t^2*u + 4192762*t^2 + 10800*t*u^5 + 196524*t*u^4 + 1324374*t*u^3 + 4224872*t*u^2 + 6451838*t*u + 3794856*t + 11232*u^5 + 152856*u^4 + 821748*u^3 + 2179504*u^2 + 2848932*u + 1466136:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 3) (0) (3*u + 8) (3*u + 9)=360*u^5 + 5082*u^4 + 28676*u^3 + 80850*u^2 + 113904*u + 64152:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 8)=504*u^5 + 7134*u^4 + 40368*u^3 + 114134*u^2 + 161220*u + 91008:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=144*u^5 + 1860*u^4 + 9566*u^3 + 24502*u^2 + 31272*u + 15912:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 9)=2016*u^5 + 29112*u^4 + 167850*u^3 + 482882*u^2 + 693012*u + 396864:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 8)=5184*u^6 + 88272*u^5 + 623328*u^4 + 2337200*u^3 + 4909310*u^2 + 5478936*u + 2538840:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 9)=5184*u^6 + 91656*u^5 + 672054*u^4 + 2616600*u^3 + 5706914*u^2 + 6612672*u + 3180888:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 8)=5184*u^6 + 86040*u^5 + 591306*u^4 + 2154480*u^3 + 4390822*u^2 + 4747044*u + 2127552:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 7)=5184*u^6 + 82800*u^5 + 545928*u^4 + 1902000*u^3 + 3693192*u^2 + 3789624*u + 1605360:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 9)=5184*u^6 + 90432*u^5 + 653388*u^4 + 2503640*u^3 + 5367568*u^2 + 6106308*u + 2880504:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 9) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 9) (3*u + 9)=5184*u^6 + 94032*u^5 + 707424*u^4 + 2826240*u^3 + 6325376*u^2 + 7520880*u + 3712032:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=3744*u^5 + 55824*u^4 + 332154*u^3 + 985488*u^2 + 1457508*u + 859368:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 4) (u + 4)=1728*u^5 + 23160*u^4 + 123110*u^3 + 324172*u^2 + 422496*u + 217824:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 4)=864*u^5 + 13536*u^4 + 84522*u^3 + 262568*u^2 + 405372*u + 248664:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=1152*u^5 + 16584*u^4 + 94566*u^3 + 267156*u^2 + 374136*u + 207888:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=432*u^5 + 6708*u^4 + 41204*u^3 + 125304*u^2 + 188832*u + 112896:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 3) (u + 4)=720*u^5 + 9996*u^4 + 55476*u^3 + 153812*u^2 + 213012*u + 117864:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 4) (u + 4)=2448*u^5 + 31884*u^4 + 163608*u^3 + 412188*u^2 + 507756*u + 243192:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 4)=2160*u^5 + 33780*u^4 + 210248*u^3 + 650440*u^2 + 999576*u + 610224:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=3024*u^5 + 43164*u^4 + 244608*u^3 + 688124*u^2 + 961284*u + 533640:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 3)=2016*u^5 + 30120*u^4 + 179088*u^3 + 529724*u^2 + 779508*u + 456552:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 4)=1728*u^5 + 24480*u^4 + 138588*u^3 + 391756*u^2 + 552744*u + 311328:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 3)=1296*u^5 + 18948*u^4 + 110498*u^3 + 321182*u^2 + 465204*u + 268560:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=2160*u^5 + 31140*u^4 + 179292*u^3 + 515272*u^2 + 739080*u + 423216:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=864*u^5 + 12216*u^4 + 69044*u^3 + 194984*u^2 + 275124*u + 155160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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

def mask : Fin 4  →  ℝ:=![1,1,-1,1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R0Mask13
