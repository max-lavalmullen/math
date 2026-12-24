import MathProofs.OrderValueSureSymmetry.GroupGapAverage
import MathProofs.OrderValueSureSymmetry.GroupSecondReciprocal
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

/-- At ranks above the crossing, a squared reciprocal penalty improves the
first-order no-high-label correction. -/
theorem group_min_refined_high (q r t x : ℝ) (q0 : 0 ≤ q) (tp : 0 < t) (rt : t < r + 1) (rp : 0 < r) (i0 : 0 ≤ x) :
    q-q*(r+1)^2/(4*t*(r+1-t)*(x+1)^2)-x/(t*r)≤
      min ((r+1)*q*(1/t)*x/(x+1)) (q-(1/t)*x/r):=by
  let a:ℝ:=(r+1)/(t*(x+1))
  let h:ℝ:=(r+1-t)/t
  have hp:0<h:=div_pos (sub_pos.mpr rt) tp
  have ip:0<x+1:=by linarith
  have A:0≤a:=by dsimp [a];positivity
  have E:a-h≤a^2/(4*h):=by
    apply (le_div_iff₀ (by positivity : 0<4*h)).mpr
    nlinarith only [sq_nonneg (a-2*h)]
  have I:a^2/(4*h)=(r+1)^2/(4*t*(r+1-t)*(x+1)^2):=by
    dsimp [a,h];field_simp [tp.ne', (sub_pos.mpr rt).ne', ip.ne'];ring
  have V:1-(r+1)*(1/t)*x/(x+1)=a-h:=by dsimp [a,h];field_simp;ring
  have L:=mul_le_mul_of_nonneg_left E q0
  have N:0≤x/(t*r):=by positivity
  have P:0≤q*(a^2/(4*h)):=by positivity
  rw [I] at L P
  have Q:q*(a-h)=q-(r+1)*q*(1/t)*x/(x+1):=by rw [←V];ring
  rw [Q] at L
  have Q2:q*((r+1)^2/(4*t*(r+1-t)*(x+1)^2))=q*(r+1)^2/(4*t*(r+1-t)*(x+1)^2):=by ring
  rw [Q2] at L P
  apply le_min
  · linarith only [L,N]
  · have E2:(1/t)*x/r=x/(t*r):=by ring
    rw [E2]
    linarith only [P]

theorem inverse_count_square_average_le (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ)(hr:r≤U.card):
    subsetAvg U r (fun T=>1/((groupCount p T:ℝ)+1)^2)≤
      2*(((U.card:ℝ)+1)*((U.card:ℝ)+2))/
      ((((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2))*(((r:ℝ)+1)*((r:ℝ)+2))):=by
  have L:=subsetAvg_mono U r (fun T=>1/((groupCount p T:ℝ)+1)^2)
    (fun T=>2*(1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)))) (by
      intro T h
      have n:0≤(groupCount p T:ℝ):=by positivity
      have p1:0<(groupCount p T:ℝ)+1:=by positivity
      have p2:0<(groupCount p T:ℝ)+2:=by positivity
      change 1/((groupCount p T:ℝ)+1)^2≤2*(1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)))
      rw [mul_one_div]
      apply (div_le_div_iff₀ (sq_pos_of_pos p1) (mul_pos p1 p2)).mpr
      nlinarith only [n,sq_nonneg (groupCount p T:ℝ)])
  rw [subsetAvg_mul] at L
  have H:=inverse_count_second_average_le U p r hr
  have T:=mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤2)
  exact L.trans (by simpa only [mul_div_assoc] using T)

theorem groupGap_avg_refined_high (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(r t:ℕ)(tp:0<t)(rt:t≤r)(hr:r≤U.card):
    q-q*(((U.card:ℝ)+1)*((U.card:ℝ)+2))/
      (2*(t:ℝ)*((r:ℝ)+1-(t:ℝ))*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)))-
      (groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ))≤
      subsetAvg U r (groupGap q (1/(t:ℝ)) r p):=by
  have tpR:0<(t:ℝ):=by exact_mod_cast tp
  have rtR:(t:ℝ)≤r:=by exact_mod_cast rt
  have rp:0<r:=by omega
  have rpR:0<(r:ℝ):=by exact_mod_cast rp
  have pr:0<(r:ℝ)+1-(t:ℝ):=by linarith
  have A:=inverse_count_square_average_le U p r hr
  have M:=group_count_mean U p r hr rp
  let C:ℝ:=q*((r:ℝ)+1)^2/(4*(t:ℝ)*((r:ℝ)+1-(t:ℝ)))
  have Cn:0≤C:=by dsimp [C];positivity
  have L:=subsetAvg_mono U r
      (fun T=>q-C*(1/((groupCount p T:ℝ)+1)^2)-(1/(t:ℝ))*((groupCount p T:ℝ)/(r:ℝ)))
      (groupGap q (1/(t:ℝ)) r p) (by
        intro T h
        have L:=group_min_refined_high q (r:ℝ) (t:ℝ) (groupCount p T:ℝ) q0 tpR (by linarith) rpR (by positivity)
        change q-C*(1/((groupCount p T:ℝ)+1)^2)-(1/(t:ℝ))*((groupCount p T:ℝ)/(r:ℝ))≤groupGap q (1/(t:ℝ)) r p T
        unfold groupGap
        have E1:C*(1/((groupCount p T:ℝ)+1)^2)=q*((r:ℝ)+1)^2/(4*(t:ℝ)*((r:ℝ)+1-(t:ℝ))*((groupCount p T:ℝ)+1)^2):=by dsimp [C];rw [div_mul_div_comm];ring
        have E2:(1/(t:ℝ))*((groupCount p T:ℝ)/(r:ℝ))=(groupCount p T:ℝ)/((t:ℝ)*(r:ℝ)):=by ring
        rw [E1,E2];exact L)
  rw [subsetAvg_sub,subsetAvg_sub,subsetAvg_const U r hr,subsetAvg_mul,subsetAvg_mul,M] at L
  have H:=mul_le_mul_of_nonneg_left A Cn
  let a:ℝ:=groupCount p U
  let m:ℝ:=U.card
  have E:C*(2*((m+1)*(m+2))/(((a+1)*(a+2))*(((r:ℝ)+1)*((r:ℝ)+2))))=
      q*((m+1)*(m+2))/(2*(t:ℝ)*((r:ℝ)+1-(t:ℝ))*((a+1)*(a+2)))*(((r:ℝ)+1)/((r:ℝ)+2)):=by
    dsimp [C,a,m];field_simp;ring
  have X:0≤q*((m+1)*(m+2))/(2*(t:ℝ)*((r:ℝ)+1-(t:ℝ))*((a+1)*(a+2))):=by positivity
  have Y:((r:ℝ)+1)/((r:ℝ)+2)≤1:=by apply (div_le_one (by positivity)).mpr;linarith
  have Z:=mul_le_mul_of_nonneg_left Y X
  rw [mul_one] at Z
  change C*subsetAvg U r _≤C*(2*((m+1)*(m+2))/(((a+1)*(a+2))*(((r:ℝ)+1)*((r:ℝ)+2)))) at H
  rw [E] at H
  have E2:(1/(t:ℝ))*(a/m)=a/((t:ℝ)*m):=by ring
  change q-C*subsetAvg U r _-(1/(t:ℝ))*(a/m)≤_ at L
  rw [E2] at L
  linarith only [L,H,Z]

#print axioms group_min_refined_high
#print axioms inverse_count_square_average_le
#print axioms groupGap_avg_refined_high
end
end HeterogeneousSure
end OrderValue
