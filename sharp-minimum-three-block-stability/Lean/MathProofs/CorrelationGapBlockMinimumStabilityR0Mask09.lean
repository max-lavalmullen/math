import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR0

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR0

namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Mask09

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 12*m^3 + 9*m^2 - 9*m

def lead (m:ℝ):ℝ := 216*m^2 - 18*m - 30

def aa (m:ℝ):ℝ := -216*m^5 + 162*m^4 - 66*m^3 + 90*m^2 - 36*m

def bb (m:ℝ):ℝ := 72*m^4 - 30*m^3 + 20*m^2 - 24*m + 6

def cc (m:ℝ):ℝ := -96*m^3 + 32*m^2 - 6*m + 6

def dd (m:ℝ):ℝ := 168*m^3 - 62*m^2 + 6*m - 6

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (3+u)):=by
  have E:(scale (3+u))=12*u^3 + 117*u^2 + 369*u + 378:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)):=by
  have E:(lead (3+u))=216*u^2 + 1278*u + 1860:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (3+u)):=by
  have E:(-cc (3+u))=96*u^3 + 832*u^2 + 2406*u + 2316:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)):=by
  have E:(dd (3+u))=168*u^3 + 1450*u^2 + 4170*u + 3990:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)-2*cc (3+u)):=by
  have E:(dd (3+u)-2*cc (3+u))=360*u^3 + 3114*u^2 + 8982*u + 8622:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0)):=by
  have E:(lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0))=864*u^4 + 10608*u^3 + 48490*u^2 + 97896*u + 73704:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=0:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (3+u)-dd (3+u)):=by
  have E:(-2*cc (3+u)-dd (3+u))=24*u^3 + 214*u^2 + 642*u + 642:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7)):=by
  have E:(2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7))=48*u^3 + 428*u^2 + 1284*u + 1284:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 3) (u + 1) (u + 1) (u + 1)=1272*u^3 + 10146*u^2 + 26190*u + 21876:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=192*u^3 + 1680*u^2 + 4770*u + 4422:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=624*u^3 + 5700*u^2 + 17334*u + 17502:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 5)=2136*u^3 + 20778*u^2 + 66654*u + 70356:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6)=216*t^3*u^2 + 1278*t^3*u + 1860*t^3 + 432*t^2*u^3 + 5868*t^2*u^2 + 23292*t^2*u + 28458*t^2 + 2808*t*u^3 + 31170*t*u^2 + 110250*t*u + 125208*t + 4512*u^3 + 46296*u^2 + 154890*u + 168966:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u):=by
  have E:raw (t + u + 3) (u) (u) (u)=216*t^5 + 864*t^4*u + 3078*t^4 + 1080*t^3*u^2 + 9810*t^3*u + 17562*t^3 + 432*t^2*u^3 + 9108*t^2*u^2 + 41772*t^2*u + 50076*t^2 + 2376*t*u^3 + 25566*t*u^2 + 78966*t*u + 71262*t + 3216*u^3 + 23868*u^2 + 55854*u + 40446:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 3) (u + 1) (u + 1) (u + 2)=864*u^3 + 7208*u^2 + 19656*u + 17568:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=72*u^3 + 710*u^2 + 2262*u + 2346:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=144*u^3 + 1196*u^2 + 3336*u + 3120:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 5)=1080*u^3 + 9962*u^2 + 30546*u + 31050:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 6)=2880*u^3 + 28304*u^2 + 91560*u + 97296:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7)=216*t^3*u^2 + 1278*t^3*u + 1860*t^3 + 432*t^2*u^3 + 6084*t^2*u^2 + 24570*t^2*u + 30318*t^2 + 3096*t*u^3 + 35082*t*u^2 + 125778*t*u + 144180*t + 5544*u^3 + 57518*u^2 + 194046*u + 213018:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u + 1):=by
  have E:raw (t + u + 3) (u) (u) (u + 1)=216*t^5 + 864*t^4*u + 3006*t^4 + 1080*t^3*u^2 + 9378*t^3*u + 16824*t^3 + 432*t^2*u^3 + 8460*t^2*u^2 + 38322*t^2*u + 47270*t^2 + 2088*t*u^3 + 22158*t*u^2 + 69826*t*u + 66606*t + 2520*u^3 + 19394*u^2 + 47850*u + 37626:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=504*u^3 + 4314*u^2 + 12090*u + 11130:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=360*u^3 + 3102*u^2 + 8934*u + 8586:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 5) (u + 5)=1584*u^3 + 14916*u^2 + 46560*u + 48048:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 6) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 6) (u + 6)=3672*u^3 + 36738*u^2 + 120546*u + 129546:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7)=216*t^3*u^2 + 1278*t^3*u + 1860*t^3 + 432*t^2*u^3 + 6300*t^2*u^2 + 25848*t^2*u + 32178*t^2 + 3384*t*u^3 + 39210*t*u^2 + 142584*t*u + 165012*t + 6624*u^3 + 69864*u^2 + 238560*u + 264240:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u + 1) (u + 1):=by
  have E:raw (t + u + 3) (u) (u + 1) (u + 1)=216*t^5 + 864*t^4*u + 2934*t^4 + 1080*t^3*u^2 + 8946*t^3*u + 15918*t^3 + 432*t^2*u^3 + 7812*t^2*u^2 + 34584*t^2*u + 43014*t^2 + 1800*t*u^3 + 18678*t*u^2 + 59064*t*u + 57780*t + 1872*u^3 + 14748*u^2 + 37536*u + 30816:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 3) (0) (3*u + 8) (3*u + 9)=72*u^3 + 618*u^2 + 1764*u + 1674:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 8)=72*u^3 + 618*u^2 + 1764*u + 1674:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=0:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 9)=336*u^3 + 2900*u^2 + 8340*u + 7980:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 8)=864*u^4 + 9720*u^3 + 40668*u^2 + 75114*u + 51738:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 9)=864*u^4 + 10296*u^3 + 45612*u^2 + 89154*u + 64944:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 8)=864*u^4 + 9336*u^3 + 37388*u^2 + 65886*u + 43164:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 7)=864*u^4 + 8784*u^3 + 32874*u^2 + 53766*u + 32460:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 9)=864*u^4 + 10080*u^3 + 43566*u^2 + 82818*u + 58500:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 9) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 9) (3*u + 9)=864*u^4 + 10704*u^3 + 49322*u^2 + 100302*u + 76020:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=624*u^3 + 5700*u^2 + 17334*u + 17502:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 4) (u + 4)=288*u^3 + 2168*u^2 + 5346*u + 4302:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 4)=144*u^3 + 1404*u^2 + 4566*u + 4902:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=192*u^3 + 1680*u^2 + 4770*u + 4422:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=72*u^3 + 710*u^2 + 2262*u + 2346:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 3) (u + 4)=120*u^3 + 954*u^2 + 2550*u + 2286:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 4) (u + 4)=408*u^3 + 2898*u^2 + 6570*u + 4650:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 4)=360*u^3 + 3518*u^2 + 11394*u + 12150:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=504*u^3 + 4314*u^2 + 12090*u + 11130:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 3)=336*u^3 + 3084*u^2 + 9336*u + 9324:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 4)=288*u^3 + 2376*u^2 + 6576*u + 6084:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 3)=216*u^3 + 1898*u^2 + 5550*u + 5388:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=360*u^3 + 3102*u^2 + 8934*u + 8586:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=144*u^3 + 1196*u^2 + 3336*u + 3120:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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

def lambdaNum (m:ℝ):ℝ:=20*m^2 - 24*m + 6
def lambdaDen (m:ℝ):ℝ:=12*m^3 + 9*m^2 - 9*m
def lambda (m:ℝ):ℝ:=lambdaNum m/lambdaDen m

theorem lambda_num (m:ℝ)(hm:3≤ m):0≤ lambdaNum m:=by
  let u:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaNum m=20*u^2 + 96*u + 114:=by unfold lambdaNum <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_den (m:ℝ)(hm:3≤ m):0< lambdaDen m:=by
  let u:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have E:lambdaDen m=12*u^3 + 117*u^2 + 369*u + 378:=by unfold lambdaDen <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem lambda_nn (m:ℝ)(hm:3≤ m):0≤ lambda m:=div_nonneg (lambda_num m hm) (lambda_den m hm).le

def mask : Fin 4  →  ℝ:=![1,-1,-1,1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R0Mask09
