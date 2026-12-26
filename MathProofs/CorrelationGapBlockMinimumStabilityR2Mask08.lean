import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR2

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR2

namespace MathProofs.CorrelationGapBlockMinimumGrid.R2Mask08

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 9*m^2 + 13*m + 4

def lead (m:ℝ):ℝ := 72*m^2 + 104*m + 32

def aa (m:ℝ):ℝ := -24*m^5 - 184*m^4 - 256*m^3 - 90*m^2 + 6*m

def bb (m:ℝ):ℝ := -8*m^4 + 56*m^3 + 96*m^2 + 28*m - 2

def cc (m:ℝ):ℝ := -32*m^3 - 64*m^2 - 32*m + 2

def dd (m:ℝ):ℝ := 72*m^3 + 104*m^2 + 32*m

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (9+u)):=by
  have E:(scale (9+u))=9*u^2 + 175*u + 850:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (9+u)):=by
  have E:(lead (9+u))=72*u^2 + 1400*u + 6800:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (9+u)):=by
  have E:(-cc (9+u))=32*u^3 + 928*u^2 + 8960*u + 28798:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (9+u)):=by
  have E:(dd (9+u))=72*u^3 + 2048*u^2 + 19400*u + 61200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (9+u)-2*cc (9+u)):=by
  have E:(dd (9+u)-2*cc (9+u))=136*u^3 + 3904*u^2 + 37320*u + 118796:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (9+u)*(3*(9+u)+2)^2-bb (9+u)-2*dd (9+u)*(3*(9+u)+2)):=by
  have E:(lead (9+u)*(3*(9+u)+2)^2-bb (9+u)-2*dd (9+u)*(3*(9+u)+2))=224*u^4 + 8896*u^3 + 132448*u^2 + 876164*u + 2172838:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (3*u + 28) (3*u + 28):=by
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 28)=32*u^4 + 1144*u^3 + 15246*u^2 + 89706*u + 196452:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_concave (u:ℝ)(hu:0≤ u):0≤ (2*cc (9+u)+dd (9+u)):=by
  have E:(2*cc (9+u)+dd (9+u))=8*u^3 + 192*u^2 + 1480*u + 3604:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem face_zero (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (0):=by
  have E:raw (u + 9) (0) (0) (0)=24*u^5 + 1264*u^4 + 26320*u^3 + 271386*u^2 + 1387686*u + 2818260:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 9) (u + 7) (u + 7) (u + 7)=576*u^3 + 16128*u^2 + 150080*u + 463964:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 8):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 8)=192*u^3 + 5496*u^2 + 52360*u + 165988:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 10)=72*u^2 + 1400*u + 6800:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 11) (u + 11) (u + 11)=192*u^3 + 6144*u^2 + 64960*u + 227188:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 12):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 12)=72*t^3*u^2 + 1400*t^3*u + 6800*t^3 + 96*t^2*u^3 + 3432*t^2*u^2 + 39480*t^2*u + 147594*t^2 + 480*t*u^3 + 15864*t*u^2 + 172200*t*u + 615570*t + 576*u^3 + 18648*u^2 + 199080*u + 701964:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (0):=by
  have E:raw (u + 9) (0) (0) (0)=24*u^5 + 1264*u^4 + 26320*u^3 + 271386*u^2 + 1387686*u + 2818260:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (1) (1):=by
  have E:raw (u + 9) (1) (1) (1)=24*u^5 + 1288*u^4 + 26896*u^3 + 274938*u^2 + 1381658*u + 2738768:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (2) (2):=by
  have E:raw (u + 9) (2) (2) (2)=24*u^5 + 1312*u^4 + 27232*u^3 + 272202*u^2 + 1321390*u + 2505664:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (3) (3):=by
  have E:raw (u + 9) (3) (3) (3)=24*u^5 + 1336*u^4 + 27328*u^3 + 263610*u^2 + 1215282*u + 2159748:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (4) (4):=by
  have E:raw (u + 9) (4) (4) (4)=24*u^5 + 1360*u^4 + 27184*u^3 + 249594*u^2 + 1071734*u + 1741820:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (5) (5):=by
  have E:raw (u + 9) (5) (5) (5)=24*u^5 + 1384*u^4 + 26800*u^3 + 230586*u^2 + 899146*u + 1292680:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 6) (u + 6):=by
  have E:raw (t + u + 9) (u + 6) (u + 6) (u + 6)=24*t^5 + 144*t^4*u + 1408*t^4 + 216*t^3*u^2 + 4888*t^3*u + 26176*t^3 + 96*t^2*u^3 + 4152*t^2*u^2 + 52824*t^2*u + 207018*t^2 + 672*t*u^3 + 21000*t*u^2 + 213288*t*u + 705918*t + 1152*u^3 + 31464*u^2 + 284760*u + 853128:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 9) (u + 7) (u + 7) (u + 8)=448*u^3 + 12704*u^2 + 119840*u + 375972:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 9)=128*u^3 + 3712*u^2 + 35840*u + 115192:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 11)=64*u^3 + 2000*u^2 + 20720*u + 71196:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 11) (u + 12):=by
  have E:raw (u + 9) (u + 11) (u + 11) (u + 12)=320*u^3 + 10144*u^2 + 106400*u + 369580:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 13):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 12) (t + u + 13)=72*t^3*u^2 + 1400*t^3*u + 6800*t^3 + 96*t^2*u^3 + 3504*t^2*u^2 + 40880*t^2*u + 154394*t^2 + 544*t*u^3 + 18152*t*u^2 + 198520*t*u + 713966*t + 768*u^3 + 24864*u^2 + 265440*u + 935952:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (0) (1):=by
  have E:raw (u + 9) (0) (0) (1)=24*u^5 + 1272*u^4 + 26584*u^3 + 274594*u^2 + 1404610*u + 2850696:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (1) (2):=by
  have E:raw (u + 9) (1) (1) (2)=24*u^5 + 1296*u^4 + 27080*u^3 + 275978*u^2 + 1379102*u + 2713200:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (2) (3):=by
  have E:raw (u + 9) (2) (2) (3)=24*u^5 + 1320*u^4 + 27336*u^3 + 271218*u^2 + 1302154*u + 2435692:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (3) (4):=by
  have E:raw (u + 9) (3) (3) (4)=24*u^5 + 1344*u^4 + 27352*u^3 + 260746*u^2 + 1182166*u + 2058972:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (4) (5):=by
  have E:raw (u + 9) (4) (4) (5)=24*u^5 + 1368*u^4 + 27128*u^3 + 244994*u^2 + 1027538*u + 1623840:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (5) (6):=by
  have E:raw (u + 9) (5) (5) (6)=24*u^5 + 1392*u^4 + 26664*u^3 + 224394*u^2 + 846670*u + 1171096:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 6) (u + 7):=by
  have E:raw (t + u + 9) (u + 6) (u + 6) (u + 7)=24*t^5 + 144*t^4*u + 1416*t^4 + 216*t^3*u^2 + 4840*t^3*u + 25960*t^3 + 96*t^2*u^3 + 4032*t^2*u^2 + 50800*t^2*u + 199378*t^2 + 608*t*u^3 + 19000*t*u^2 + 193928*t*u + 647962*t + 960*u^3 + 26544*u^2 + 243600*u + 741540:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 9) (u + 7) (u + 8) (u + 8)=320*u^3 + 9136*u^2 + 86800*u + 274380:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 9)=64*u^3 + 1856*u^2 + 17920*u + 57596:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 11) (u + 11)=128*u^3 + 4000*u^2 + 41440*u + 142392:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 11) (u + 12) (u + 12):=by
  have E:raw (u + 9) (u + 11) (u + 12) (u + 12)=448*u^3 + 14288*u^2 + 150640*u + 525572:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 9) (t + u + 12) (t + u + 13) (t + u + 13):=by
  have E:raw (u + 9) (t + u + 12) (t + u + 13) (t + u + 13)=72*t^3*u^2 + 1400*t^3*u + 6800*t^3 + 96*t^2*u^3 + 3576*t^2*u^2 + 42280*t^2*u + 161194*t^2 + 608*t*u^3 + 20512*t*u^2 + 226240*t*u + 819162*t + 960*u^3 + 31296*u^2 + 336000*u + 1190340:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low0 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (1) (1):=by
  have E:raw (u + 9) (0) (1) (1)=24*u^5 + 1280*u^4 + 26776*u^3 + 275754*u^2 + 1402134*u + 2821932:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (2) (2):=by
  have E:raw (u + 9) (1) (2) (2)=24*u^5 + 1304*u^4 + 27192*u^3 + 275042*u^2 + 1358546*u + 2633232:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (2) (3) (3):=by
  have E:raw (u + 9) (2) (3) (3)=24*u^5 + 1328*u^4 + 27368*u^3 + 268330*u^2 + 1266318*u + 2318120:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (3) (4) (4):=by
  have E:raw (u + 9) (3) (4) (4)=24*u^5 + 1352*u^4 + 27304*u^3 + 256050*u^2 + 1133850*u + 1917396:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (4) (5) (5):=by
  have E:raw (u + 9) (4) (5) (5)=24*u^5 + 1376*u^4 + 27000*u^3 + 238634*u^2 + 969542*u + 1471860:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_low5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (5) (6) (6):=by
  have E:raw (u + 9) (5) (6) (6)=24*u^5 + 1400*u^4 + 26456*u^3 + 216514*u^2 + 781794*u + 1022312:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 9) (u + 6) (u + 7) (u + 7):=by
  have E:raw (t + u + 9) (u + 6) (u + 7) (u + 7)=24*t^5 + 144*t^4*u + 1424*t^4 + 216*t^3*u^2 + 4792*t^3*u + 25672*t^3 + 96*t^2*u^3 + 3912*t^2*u^2 + 48632*t^2*u + 190122*t^2 + 544*t*u^3 + 16928*t*u^2 + 172736*t*u + 579006*t + 768*u^3 + 21408*u^2 + 198240*u + 609552:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 28)=32*u^4 + 1144*u^3 + 15246*u^2 + 89706*u + 196452:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (0) (3*u + 28) (3*u + 29):=by
  have E:raw (u + 9) (0) (3*u + 28) (3*u + 29)=16*u^4 + 608*u^3 + 8638*u^2 + 54378*u + 127976:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 28) (3*u + 28):=by
  have E:raw (u + 9) (1) (3*u + 28) (3*u + 28)=256*u^4 + 9784*u^3 + 140214*u^2 + 893030*u + 2132888:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 28) (3*u + 29):=by
  have E:raw (u + 9) (1) (3*u + 28) (3*u + 29)=240*u^4 + 9392*u^3 + 137774*u^2 + 897902*u + 2193612:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (1) (3*u + 29) (3*u + 29):=by
  have E:raw (u + 9) (1) (3*u + 29) (3*u + 29)=224*u^4 + 8928*u^3 + 133358*u^2 + 884774*u + 2199936:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 10)=72*u^2 + 1400*u + 6800:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 10) (u + 11)=64*u^3 + 2000*u^2 + 20720*u + 71196:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 10) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 10) (u + 11) (u + 11)=128*u^3 + 4000*u^2 + 41440*u + 142392:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 10) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 10) (u + 10)=64*u^3 + 1784*u^2 + 16520*u + 50796:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 10) (u + 11)=128*u^3 + 3568*u^2 + 33040*u + 101592:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 11) (u + 11)=192*u^3 + 5280*u^2 + 48160*u + 145588:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 10)=128*u^3 + 3784*u^2 + 37240*u + 121992:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 11)=192*u^3 + 5712*u^2 + 56560*u + 186388:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 8):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 8)=192*u^3 + 5496*u^2 + 52360*u + 165988:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 8) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 8) (u + 9)=128*u^3 + 3712*u^2 + 35840*u + 115192:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 10):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 10)=64*u^3 + 1856*u^2 + 17920*u + 57596:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 11):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 11)=128*u^3 + 3712*u^2 + 35840*u + 115192:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 8) (u + 9) (u + 9):=by
  have E:raw (u + 9) (u + 8) (u + 9) (u + 9)=64*u^3 + 1856*u^2 + 17920*u + 57596:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 10) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 10) (u + 11)=64*u^3 + 1856*u^2 + 17920*u + 57596:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 11) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 11) (u + 11)=128*u^3 + 3712*u^2 + 35840*u + 115192:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E] <;> positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 9) (u + 9) (u + 9) (u + 11):=by
  have E:raw (u + 9) (u + 9) (u + 9) (u + 11)=64*u^3 + 1856*u^2 + 17920*u + 57596:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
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

def mask : Fin 4  →  ℝ:=![1,-1,-1,-1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R2Mask08
