import MathProofs.CorrelationGapBlockExcludedGrid

import MathProofs.CorrelationGapBlockMinimumStabilityTypesR0

import MathProofs.CorrelationGapBlockMinimumStabilityCoordR0

namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Mask03

open Finset

noncomputable section

set_option maxHeartbeats 600000

set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

def scale (m:ℝ):ℝ := 72*m^5 + 42*m^4 - 75*m^3 + 9*m

def lead (m:ℝ):ℝ := 1296*m^4 - 324*m^3 - 378*m^2 + 48*m + 30

def aa (m:ℝ):ℝ := -1296*m^7 + 1836*m^6 - 108*m^5 + 60*m^4 - 168*m^3 - 72*m^2 + 36*m

def bb (m:ℝ):ℝ := 432*m^6 - 540*m^5 - 42*m^4 - 40*m^3 + 46*m^2 + 30*m - 6

def cc (m:ℝ):ℝ := -576*m^5 + 336*m^4 + 40*m^3 - 44*m^2 + 18*m - 6

def dd (m:ℝ):ℝ := 1008*m^5 - 516*m^4 - 40*m^3 + 108*m^2 - 48*m

def raw (m x y z:ℝ):ℝ:=lead m*(x*y*z)-aa m-bb m*(x+y+z)-cc m*(x*x+y*y+z*z)-dd m*(x*y+y*z+z*x)

theorem raw_eq (m x y z:ℝ)(h:lead m≠ 0):lead m*residual (aa m/lead m) (bb m/lead m) (cc m/lead m) (dd m/lead m) x y z=raw m x y z:=by unfold residual raw;field_simp [h] <;> ring

theorem scale_pos (u:ℝ)(hu:0≤ u):0< (scale (3+u)):=by
  have E:(scale (3+u))=72*u^5 + 1122*u^4 + 6909*u^3 + 21033*u^2 + 31680*u + 18900:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem lead_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)):=by
  have E:(lead (3+u))=1296*u^4 + 15228*u^3 + 66690*u^2 + 129000*u + 93000:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem cc_nonpos (u:ℝ)(hu:0≤ u):0≤ (-cc (3+u)):=by
  have E:(-cc (3+u))=576*u^5 + 8304*u^4 + 47768*u^3 + 137060*u^2 + 196158*u + 112020:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem dd_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)):=by
  have E:(dd (3+u))=1008*u^5 + 14604*u^4 + 84488*u^3 + 244044*u^2 + 352032*u + 202896:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem threshold_pos (u:ℝ)(hu:0≤ u):0< (dd (3+u)-2*cc (3+u)):=by
  have E:(dd (3+u)-2*cc (3+u))=2160*u^5 + 31212*u^4 + 180024*u^3 + 518164*u^2 + 744348*u + 426936:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem end_pos (u:ℝ)(hu:0≤ u):0< (lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0)):=by
  have E:(lead (3+u)*(3*(3+u)+0)^2-bb (3+u)-2*dd (3+u)*(3*(3+u)+0))=5184*u^6 + 94032*u^5 + 707520*u^4 + 2826544*u^3 + 6323408*u^2 + 7511202*u + 3701148:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem face_end (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=288*u^5 + 4008*u^4 + 22096*u^3 + 60152*u^2 + 80568*u + 42288:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem face_convex (u:ℝ)(hu:0≤ u):0≤ (-2*cc (3+u)-dd (3+u)):=by
  have E:(-2*cc (3+u)-dd (3+u))=144*u^5 + 2004*u^4 + 11048*u^3 + 30076*u^2 + 40284*u + 21144:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem face_slope (u:ℝ)(hu:0≤ u):0≤ (2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7)):=by
  have E:(2*bb (3+u)+(4*cc (3+u)+2*dd (3+u))*(3*u + 7))=432*u^5 + 6012*u^4 + 33144*u^3 + 90228*u^2 + 120852*u + 63432:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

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
  have E:raw (u + 3) (u + 1) (u + 1) (u + 1)=6768*u^5 + 91356*u^4 + 485598*u^3 + 1267086*u^2 + 1617204*u + 803568:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=720*u^5 + 9996*u^4 + 54612*u^3 + 146322*u^2 + 191544*u + 97512:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=4176*u^5 + 62412*u^4 + 371676*u^3 + 1102062*u^2 + 1626492*u + 955632:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 5)=13680*u^5 + 211740*u^4 + 1302462*u^3 + 3978846*u^2 + 6035100*u + 3635808:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 6)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 50112*t^2*u^4 + 364014*t^2*u^3 + 1266468*t^2*u^2 + 2133378*t^2*u + 1401372*t^2 + 17280*t*u^5 + 290592*t*u^4 + 1916232*t*u^3 + 6209358*t*u^2 + 9905742*t*u + 6233292*t + 28368*u^5 + 453516*u^4 + 2869908*u^3 + 8988426*u^2 + 13936464*u + 8560728:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d0_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u):=by
  have E:raw (t + u + 3) (u) (u) (u)=1296*t^7 + 7776*t^6*u + 25380*t^6 + 18144*t^5*u^2 + 130572*t^5*u + 212004*t^5 + 20736*t^4*u^3 + 253260*t^4*u^2 + 909486*t^4*u + 978420*t^4 + 11664*t^3*u^4 + 230148*t^3*u^3 + 1407744*t^3*u^2 + 3361272*t^3*u + 2691888*t^3 + 2592*t^2*u^5 + 95904*t^2*u^4 + 953046*t^2*u^3 + 3892344*t^2*u^2 + 6946170*t^2*u + 4410252*t^2 + 13824*t*u^5 + 260784*t*u^4 + 1743552*t*u^3 + 5349054*t*u^2 + 7602966*t*u + 3978792*t + 18000*u^5 + 234060*u^4 + 1187772*u^3 + 2920086*u^2 + 3439620*u + 1522368:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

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
  have E:raw (u + 3) (u + 1) (u + 1) (u + 2)=4464*u^5 + 61884*u^4 + 339430*u^3 + 919622*u^2 + 1229016*u + 647112:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_near1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=144*u^5 + 2268*u^4 + 14068*u^3 + 42960*u^2 + 64608*u + 38304:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=1008*u^5 + 14364*u^4 + 81718*u^3 + 232054*u^2 + 328956*u + 186240:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 5)=7056*u^5 + 105948*u^4 + 633748*u^3 + 1887044*u^2 + 2796060*u + 1648920:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 5) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 5) (u + 6)=18288*u^5 + 284796*u^4 + 1761526*u^3 + 5408070*u^2 + 8239920*u + 4984344:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 6) (t + u + 7)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 51408*t^2*u^4 + 379242*t^2*u^3 + 1333158*t^2*u^2 + 2262378*t^2*u + 1494372*t^2 + 19008*t*u^5 + 324000*t*u^4 + 2158908*t*u^3 + 7053670*t*u^2 + 11327994*t*u + 7167540*t + 34704*u^5 + 558684*u^4 + 3556420*u^3 + 11195272*u^2 + 17434536*u + 10750512:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d1_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u) (u + 1):=by
  have E:raw (t + u + 3) (u) (u) (u + 1)=1296*t^7 + 7776*t^6*u + 24948*t^6 + 18144*t^5*u^2 + 127116*t^5*u + 205344*t^5 + 20736*t^4*u^3 + 243756*t^4*u^2 + 863586*t^4*u + 936546*t^4 + 11664*t^3*u^4 + 218052*t^3*u^3 + 1305972*t^3*u^2 + 3120336*t^3*u + 2555520*t^3 + 2592*t^2*u^5 + 88560*t^2*u^4 + 856530*t^2*u^3 + 3487470*t^2*u^2 + 6323098*t^2*u + 4170814*t^2 + 12096*t*u^5 + 222768*t*u^4 + 1489116*t*u^3 + 4641014*t*u^2 + 6812342*t*u + 3769104*t + 13968*u^5 + 185436*u^4 + 966436*u^3 + 2461900*u^2 + 3048180*u + 1454664:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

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
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=2448*u^5 + 34332*u^4 + 190692*u^3 + 523804*u^2 + 710796*u + 380760:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_near2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=2448*u^5 + 35484*u^4 + 205140*u^3 + 591200*u^2 + 849240*u + 486384:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_near3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 5) (u + 5):=by
  have E:raw (u + 3) (u + 4) (u + 5) (u + 5)=10224*u^5 + 155292*u^4 + 938934*u^3 + 2823742*u^2 + 4222596*u + 2511312:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_near4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 5) (u + 6) (u + 6):=by
  have E:raw (u + 3) (u + 5) (u + 6) (u + 6)=23184*u^5 + 364956*u^4 + 2278932*u^3 + 7055700*u^2 + 10830708*u + 6594984:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_high (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7):=by
  have E:raw (u + 3) (t + u + 6) (t + u + 7) (t + u + 7)=1296*t^3*u^4 + 15228*t^3*u^3 + 66690*t^3*u^2 + 129000*t^3*u + 93000*t^3 + 2592*t^2*u^5 + 52704*t^2*u^4 + 394470*t^2*u^3 + 1399848*t^2*u^2 + 2391378*t^2*u + 1587372*t^2 + 20736*t*u^5 + 358704*t*u^4 + 2416812*t*u^3 + 7964672*t*u^2 + 12879246*t*u + 8194788*t + 41328*u^5 + 672252*u^4 + 4316502*u^3 + 13687214*u^2 + 21447576*u + 13295400:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem d2_lowtail (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ raw (t + u + 3) (u) (u + 1) (u + 1):=by
  have E:raw (t + u + 3) (u) (u + 1) (u + 1)=1296*t^7 + 7776*t^6*u + 24516*t^6 + 18144*t^5*u^2 + 123660*t^5*u + 197676*t^5 + 20736*t^4*u^3 + 234252*t^4*u^2 + 813942*t^4*u + 880068*t^4 + 11664*t^3*u^4 + 205956*t^3*u^3 + 1199304*t^3*u^2 + 2836212*t^3*u + 2334664*t^3 + 2592*t^2*u^5 + 81216*t^2*u^4 + 757710*t^2*u^3 + 3040656*t^2*u^2 + 5513252*t^2*u + 3687332*t^2 + 10368*t*u^5 + 184896*t*u^4 + 1221948*t*u^3 + 3812890*t*u^2 + 5662630*t*u + 3207384*t + 10224*u^5 + 137436*u^4 + 727302*u^3 + 1888670*u^2 + 2397708*u + 1184064:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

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
  have E:raw (u + 3) (0) (3*u + 8) (3*u + 9)=504*u^5 + 7302*u^4 + 42244*u^3 + 122022*u^2 + 176016*u + 101448:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor1 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 8)=648*u^5 + 9306*u^4 + 53292*u^3 + 152098*u^2 + 216300*u + 122592:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor2 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 7)=288*u^5 + 4008*u^4 + 22096*u^3 + 60152*u^2 + 80568*u + 42288:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor3 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (0) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (0) (3*u + 7) (3*u + 9)=2160*u^5 + 31212*u^4 + 180024*u^3 + 518164*u^2 + 744348*u + 426936:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor4 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 8)=5184*u^6 + 88848*u^5 + 631632*u^4 + 2384272*u^3 + 5040826*u^2 + 5660424*u + 2637960:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor5 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 8) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 8) (3*u + 9)=5184*u^6 + 92232*u^5 + 680382*u^4 + 2663922*u^3 + 5839324*u^2 + 6795408*u + 3280512:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor6 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 8):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 8)=5184*u^6 + 86616*u^5 + 599490*u^4 + 2200158*u^3 + 4516448*u^2 + 4917756*u + 2219448:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor7 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 7):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 7)=5184*u^6 + 83376*u^5 + 554040*u^4 + 1946784*u^3 + 3814716*u^2 + 3952056*u + 1691040:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor8 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 7) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 7) (3*u + 9)=5184*u^6 + 91008*u^5 + 661548*u^4 + 2549068*u^3 + 5492300*u^2 + 6275772*u + 2971896:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor9 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (1) (3*u + 9) (3*u + 9):=by
  have E:raw (u + 3) (1) (3*u + 9) (3*u + 9)=5184*u^6 + 94608*u^5 + 715824*u^4 + 2874312*u^3 + 6460468*u^2 + 7707360*u + 3813168:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor10 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 4) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 4) (u + 4) (u + 4)=4176*u^5 + 62412*u^4 + 371676*u^3 + 1102062*u^2 + 1626492*u + 955632:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor11 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 4) (u + 4)=1872*u^5 + 25164*u^4 + 134140*u^3 + 354458*u^2 + 464304*u + 241176:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor12 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 4)=720*u^5 + 11148*u^4 + 69060*u^3 + 213718*u^2 + 329988*u + 203136:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor13 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 2)=720*u^5 + 9996*u^4 + 54612*u^3 + 146322*u^2 + 191544*u + 97512:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor14 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 2) (u + 2) (u + 3)=144*u^5 + 2268*u^4 + 14068*u^3 + 42960*u^2 + 64608*u + 38304:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor15 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 2) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 2) (u + 3) (u + 4)=720*u^5 + 9852*u^4 + 53832*u^3 + 147028*u^2 + 200988*u + 110136:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor16 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 4) (u + 4)=2448*u^5 + 31452*u^4 + 158676*u^3 + 391836*u^2 + 471684*u + 220008:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor17 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 4)=1872*u^5 + 29052*u^4 + 179824*u^3 + 554528*u^2 + 851304*u + 520176:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor18 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 2):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 2)=2448*u^5 + 34332*u^4 + 190692*u^3 + 523804*u^2 + 710796*u + 380760:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor19 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 2) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 2) (u + 3)=1584*u^5 + 23388*u^4 + 137490*u^3 + 402106*u^2 + 584892*u + 338448:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor20 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 4)=1584*u^5 + 21948*u^4 + 121482*u^3 + 336122*u^2 + 465336*u + 258072:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor21 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 1) (u + 3) (u + 3):=by
  have E:raw (u + 3) (u + 1) (u + 3) (u + 3)=1008*u^5 + 14364*u^4 + 81718*u^3 + 232054*u^2 + 328956*u + 186240:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor22 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 4) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 4) (u + 4)=2448*u^5 + 35484*u^4 + 205140*u^3 + 591200*u^2 + 849240*u + 486384:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

theorem neighbor23 (u:ℝ)(hu:0≤ u):0≤ raw (u + 3) (u + 3) (u + 3) (u + 4):=by
  have E:raw (u + 3) (u + 3) (u + 3) (u + 4)=1008*u^5 + 14364*u^4 + 81718*u^3 + 232054*u^2 + 328956*u + 186240:=by simp only [raw,lead,aa,bb,cc,dd,scale] <;> ring
  rw [E]
  positivity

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

def mask : Fin 4  →  ℝ:=![-1,-1,1,1]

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
end MathProofs.CorrelationGapBlockMinimumGrid.R0Mask03
