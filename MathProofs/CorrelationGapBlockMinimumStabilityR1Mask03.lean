import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR1

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR1

namespace MathProofs.CorrelationGapBlockMinimumGrid.R1Mask03

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 24*m^4 - 6*m^3 - 27*m^2 - 9*m

def lead (m:ℝ):ℝ := 432*m^3 + 468*m^2 + 90*m - 18

def aa (m:ℝ):ℝ := -432*m^6 - 972*m^5 - 672*m^4 - 348*m^3 - 180*m^2 - 36*m

def bb (m:ℝ):ℝ := 144*m^5 + 300*m^4 + 178*m^3 + 94*m^2 + 48*m + 6

def cc (m:ℝ):ℝ := -192*m^4 - 272*m^3 - 136*m^2 - 36*m - 6

def dd (m:ℝ):ℝ := 336*m^4 + 452*m^3 + 228*m^2 + 48*m

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (2+u)):=by
  have E:(scale (2+u))=24*u^4 + 186*u^3 + 513*u^2 + 579*u + 210:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)):=by
  have E:(lead (2+u))=432*u^3 + 3060*u^2 + 7146*u + 5490:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (2+u)):=by
  have E:(-cc (2+u))=192*u^4 + 1808*u^3 + 6376*u^2 + 9988*u + 5870:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)):=by
  have E:(dd (2+u))=336*u^4 + 3140*u^3 + 11004*u^2 + 17136*u + 10000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (2+u)-2*cc (2+u)):=by
  have E:(dd (2+u)-2*cc (2+u))=720*u^4 + 6756*u^3 + 23756*u^2 + 37112*u + 21740:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1)):=by
  have E:(lead (2+u)*(3*(2+u)+1)^2-bb (2+u)-2*dd (2+u)*(3*(2+u)+1))=1728*u^5 + 20400*u^4 + 95680*u^3 + 222728*u^2 + 257150*u + 117700:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=96*u^4 + 952*u^3 + 3496*u^2 + 5680*u + 3480:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (2+u)-dd (2+u)):=by
  have E:(-2*cc (2+u)-dd (2+u))=48*u^4 + 476*u^3 + 1748*u^2 + 2840*u + 1740:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5)):=by
  have E:(2*bb (2+u)+(4*cc (2+u)+2*dd (2+u))*(3*u + 5))=144*u^4 + 1428*u^3 + 5244*u^2 + 8520*u + 5220:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u) (u)=4560*u^4 + 38124*u^3 + 116406*u^2 + 153210*u + 73080:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=1392*u^4 + 12396*u^3 + 40956*u^2 + 59562*u + 32250:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=240*u^4 + 2412*u^3 + 8820*u^2 + 13926*u + 8010:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 4)=2256*u^4 + 23340*u^3 + 88854*u^2 + 147690*u + 90480:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 5)=432*t^3*u^3 + 3060*t^3*u^2 + 7146*t^3*u + 5490*t^3 + 864*t^2*u^4 + 11664*t^2*u^3 + 53454*t^2*u^2 + 102216*t^2*u + 69960*t^2 + 4608*t*u^4 + 52896*t*u^3 + 218976*t*u^2 + 390390*t*u + 253920*t + 6000*u^4 + 65004*u^3 + 257436*u^2 + 443010*u + 279930:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u - 1):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u - 1)=432*t^6 + 2160*t^5*u + 6588*t^5 + 3888*t^4*u^2 + 28584*t^4*u + 41100*t^4 + 3024*t^3*u^3 + 43164*t^3*u^2 + 148674*t^3*u + 134310*t^3 + 864*t^2*u^4 + 26928*t^2*u^3 + 176358*t^2*u^2 + 380232*t^2*u + 242538*t^2 + 5760*t*u^4 + 78240*t*u^3 + 314652*t*u^2 + 478362*t*u + 229590*t + 9456*u^4 + 74220*u^3 + 206964*u^2 + 236910*u + 89130:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u) (u + 1)=3408*u^4 + 29484*u^3 + 94094*u^2 + 131258*u + 67640:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=816*u^4 + 7644*u^3 + 26740*u^2 + 41440*u + 24040:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=816*u^4 + 8028*u^3 + 29156*u^2 + 46340*u + 27200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 4) (u + 5)=3408*u^4 + 35436*u^3 + 135646*u^2 + 226810*u + 139840:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 5) (t + u + 6)=432*t^3*u^3 + 3060*t^3*u^2 + 7146*t^3*u + 5490*t^3 + 864*t^2*u^4 + 12096*t^2*u^3 + 56514*t^2*u^2 + 109362*t^2*u + 75450*t^2 + 5184*t*u^4 + 60672*t*u^3 + 254612*t*u^2 + 458534*t*u + 300560*t + 7728*u^4 + 84444*u^3 + 336804*u^2 + 583128*u + 370440:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u - 1) (u):=by
  have E:raw (t + u + 2) (u - 1) (u - 1) (u)=432*t^6 + 2160*t^5*u + 6444*t^5 + 3888*t^4*u^2 + 27576*t^4*u + 39840*t^4 + 3024*t^3*u^3 + 41004*t^3*u^2 + 140106*t^3*u + 130876*t^3 + 864*t^2*u^4 + 25056*t^2*u^3 + 161274*t^2*u^2 + 354554*t^2*u + 241348*t^2 + 5184*t*u^4 + 68736*t*u^3 + 280744*t*u^2 + 447394*t*u + 237340*t + 7728*u^4 + 62556*u^3 + 182676*u^2 + 225420*u + 97440:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (u) (u + 1) (u + 1)=2352*u^4 + 20764*u^3 + 67924*u^2 + 97660*u + 52200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=336*u^4 + 3244*u^3 + 11726*u^2 + 18818*u + 11320:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=48*u^4 + 412*u^3 + 1236*u^2 + 1488*u + 560:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 4) (u + 4)=1488*u^4 + 14860*u^3 + 54814*u^2 + 88546*u + 52860:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 2) (u + 4) (u + 5) (u + 5)=4656*u^4 + 49180*u^3 + 190820*u^2 + 322868*u + 201160:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 2) (t + u + 5) (t + u + 6) (t + u + 6)=432*t^3*u^3 + 3060*t^3*u^2 + 7146*t^3*u + 5490*t^3 + 864*t^2*u^4 + 12528*t^2*u^3 + 59574*t^2*u^2 + 116508*t^2*u + 80940*t^2 + 5760*t*u^4 + 68880*t*u^3 + 293308*t*u^2 + 533824*t*u + 352690*t + 9552*u^4 + 105964*u^3 + 427614*u^2 + 747330*u + 478400:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 2) (u - 1) (u) (u):=by
  have E:raw (t + u + 2) (u - 1) (u) (u)=432*t^6 + 2160*t^5*u + 6300*t^5 + 3888*t^4*u^2 + 26568*t^4*u + 38244*t^4 + 3024*t^3*u^3 + 38844*t^3*u^2 + 130626*t^3*u + 123870*t^3 + 864*t^2*u^4 + 23184*t^2*u^3 + 145470*t^2*u^2 + 321220*t^2*u + 226094*t^2 + 4608*t*u^4 + 59184*t*u^3 + 242240*t*u^2 + 395444*t*u + 220808*t + 6096*u^4 + 50380*u^3 + 151470*u^2 + 195138*u + 90260:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 7)=720*u^4 + 6756*u^3 + 23756*u^2 + 37112*u + 21740:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 5)=96*u^4 + 952*u^3 + 3496*u^2 + 5680*u + 3480:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (0) (3*u + 5) (3*u + 6)=216*u^4 + 2046*u^3 + 7250*u^2 + 11408*u + 6740:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (0) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (0) (3*u + 6) (3*u + 7)=168*u^4 + 1570*u^3 + 5502*u^2 + 8568*u + 5000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 7) (3*u + 7)=1728*u^5 + 20592*u^4 + 97488*u^3 + 229104*u^2 + 267138*u + 123570:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 7)=1728*u^5 + 19392*u^4 + 86116*u^3 + 189152*u^2 + 205538*u + 88450:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 5):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 5)=1728*u^5 + 16848*u^4 + 63912*u^3 + 117424*u^2 + 103978*u + 35290:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 5) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 5) (3*u + 6)=1728*u^5 + 17928*u^4 + 73206*u^3 + 146912*u^2 + 144770*u + 56000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 7):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 7)=1728*u^5 + 19800*u^4 + 89994*u^3 + 202752*u^2 + 226350*u + 100140:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (1) (3*u + 6) (3*u + 6):=by
  have E:raw (u + 2) (1) (3*u + 6) (3*u + 6)=1728*u^5 + 18672*u^4 + 79792*u^3 + 168456*u^2 + 175572*u + 72200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 3)=240*u^4 + 2412*u^3 + 8820*u^2 + 13926*u + 8010:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 3) (u + 3) (u + 4)=816*u^4 + 8028*u^3 + 29156*u^2 + 46340*u + 27200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 3)=240*u^4 + 2028*u^3 + 6404*u^2 + 9026*u + 4850:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 3) (u + 4)=624*u^4 + 5212*u^3 + 16096*u^2 + 21856*u + 11100:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 3)=624*u^4 + 6508*u^3 + 25276*u^2 + 43294*u + 27570:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 4)=816*u^4 + 8988*u^3 + 36564*u^2 + 65124*u + 42840:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 1):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 1)=1392*u^4 + 12396*u^3 + 40956*u^2 + 59562*u + 32250:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 1) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 1) (u + 2)=816*u^4 + 7644*u^3 + 26740*u^2 + 41440*u + 24040:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 3)=240*u^4 + 2460*u^3 + 9464*u^2 + 16172*u + 10340:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 4)=528*u^4 + 5292*u^3 + 19954*u^2 + 33502*u + 21100:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 2) (u + 1) (u + 2) (u + 2)=336*u^4 + 3244*u^3 + 11726*u^2 + 18818*u + 11320:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 3):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 3)=48*u^4 + 412*u^3 + 1236*u^2 + 1488*u + 560:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 3) (u + 4)=528*u^4 + 4812*u^3 + 16250*u^2 + 24110*u + 13280:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 2) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 2) (u + 2) (u + 2) (u + 4)=336*u^4 + 3244*u^3 + 11726*u^2 + 18818*u + 11320:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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

def mask : Fin 4  →  ℝ:=![-1,-1,1,1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R1Mask03
