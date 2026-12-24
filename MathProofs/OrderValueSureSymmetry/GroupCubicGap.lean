import MathProofs.OrderValueSureSymmetry.GroupGapAverage
import MathProofs.OrderValueSureSymmetry.GroupThirdReciprocal
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- A cubic reciprocal estimate produces a summable inverse-square
rank tail, rather than a harmonic loss. -/
theorem group_min_cubic_high (q r t x : ℝ) (q0 : 0  ≤  q) (tp : 0 < t) (rt : t < r + 1) (rp : 0 < r) (i0 : 0  ≤  x) :
    q-q*(r+1)^3/(t*(r+1-t)^2*(x+1)^3)-x/(t*r) ≤ 
      min ((r+1)*q*(1/t)*x/(x+1)) (q-(1/t)*x/r):=by
  let a:ℝ:=(r+1)/(t*(x+1))
  let h:ℝ:=(r+1-t)/t
  have hp:0<h:=div_pos (sub_pos.mpr rt) tp
  have ip:0<x+1:=by linarith
  have A:0 ≤ a:=by dsimp [a];positivity
  have E:a-h ≤ a^3/h^2:=by
    by_cases H:a ≤ h
    · exact (sub_nonpos.mpr H).trans (by positivity)
    · apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
      have I:h^2 ≤ a^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge H)) (show 0 ≤ a+h by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left I A,mul_nonneg hp.le (sq_nonneg h)]
  have I:a^3/h^2=(r+1)^3/(t*(r+1-t)^2*(x+1)^3):=by
    dsimp [a,h];field_simp [tp.ne', (sub_pos.mpr rt).ne', ip.ne'];ring
  have V:1-(r+1)*(1/t)*x/(x+1)=a-h:=by dsimp [a,h];field_simp;ring
  have L:=mul_le_mul_of_nonneg_left E q0
  have N:0 ≤ x/(t*r):=by positivity
  have P:0 ≤ q*(a^3/h^2):=by positivity
  rw [I] at L P
  have Q:q*(a-h)=q-(r+1)*q*(1/t)*x/(x+1):=by rw [←V];ring
  rw [Q] at L
  have Q2:q*((r+1)^3/(t*(r+1-t)^2*(x+1)^3))=q*(r+1)^3/(t*(r+1-t)^2*(x+1)^3):=by ring
  rw [Q2] at L P
  apply le_min
  · linarith only [L,N]
  · have E2:(1/t)*x/r=x/(t*r):=by ring
    rw [E2]
    linarith only [P]

theorem inverse_count_cube_average_le (U:Finset α)(p:α → Prop)[DecidablePred p](r:ℕ)(hr:r ≤ U.card):
    subsetAvg U r (fun T=>1/((groupCount p T:ℝ)+1)^3) ≤ 
      6*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3))*(((r:ℝ)+1)*((r:ℝ)+2)*((r:ℝ)+3))):=by
  have L:=subsetAvg_mono U r (fun T=>1/((groupCount p T:ℝ)+1)^3)
    (fun T=>6*(1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)*((groupCount p T:ℝ)+3)))) (by
      intro T h
      let x:ℝ:=groupCount p T
      have n:0 ≤ x:=by dsimp [x];positivity
      have p1:0<x+1:=by positivity
      have p2:0<x+2:=by positivity
      have p3:0<x+3:=by positivity
      change 1/(x+1)^3 ≤ 6*(1/((x+1)*(x+2)*(x+3)))
      rw [mul_one_div]
      apply (div_le_div_iff₀ (pow_pos p1 _) (mul_pos (mul_pos p1 p2) p3)).mpr
      have E:(x+2)*(x+3) ≤ 6*(x+1)^2:=by nlinarith only [n,sq_nonneg x]
      nlinarith only [mul_le_mul_of_nonneg_left E p1.le])
  rw [subsetAvg_mul] at L
  have H:=inverse_count_third_average_le U p r hr
  have T:=mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 6)
  exact L.trans (by simpa only [mul_div_assoc] using T)

theorem groupGap_avg_cubic_high (U:Finset α)(p:α → Prop)[DecidablePred p]
    (q:ℝ)(q0:0 ≤ q)(r t:ℕ)(tp:0<t)(rt:t ≤ r)(hr:r ≤ U.card):
    q-6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((t:ℝ)*((r:ℝ)+1-(t:ℝ))^2*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3)))-
      (groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)) ≤ 
      subsetAvg U r (groupGap q (1/(t:ℝ)) r p):=by
  have tpR:0<(t:ℝ):=by exact_mod_cast tp
  have rtR:(t:ℝ) ≤ r:=by exact_mod_cast rt
  have rp:0<r:=by omega
  have rpR:0<(r:ℝ):=by exact_mod_cast rp
  have pr:0<(r:ℝ)+1-(t:ℝ):=by linarith
  have A:=inverse_count_cube_average_le U p r hr
  have M:=group_count_mean U p r hr rp
  let C:ℝ:=q*((r:ℝ)+1)^3/((t:ℝ)*((r:ℝ)+1-(t:ℝ))^2)
  have Cn:0 ≤ C:=by dsimp [C];positivity
  have L:=subsetAvg_mono U r
      (fun T=>q-C*(1/((groupCount p T:ℝ)+1)^3)-(1/(t:ℝ))*((groupCount p T:ℝ)/(r:ℝ)))
      (groupGap q (1/(t:ℝ)) r p) (by
        intro T h
        have L:=group_min_cubic_high q (r:ℝ) (t:ℝ) (groupCount p T:ℝ) q0 tpR (by linarith) rpR (by positivity)
        change q-C*(1/((groupCount p T:ℝ)+1)^3)-(1/(t:ℝ))*((groupCount p T:ℝ)/(r:ℝ)) ≤ groupGap q (1/(t:ℝ)) r p T
        unfold groupGap
        have E1:C*(1/((groupCount p T:ℝ)+1)^3)=q*((r:ℝ)+1)^3/((t:ℝ)*((r:ℝ)+1-(t:ℝ))^2*((groupCount p T:ℝ)+1)^3):=by dsimp [C];rw [div_mul_div_comm];ring
        have E2:(1/(t:ℝ))*((groupCount p T:ℝ)/(r:ℝ))=(groupCount p T:ℝ)/((t:ℝ)*(r:ℝ)):=by ring
        rw [E1,E2];exact L)
  rw [subsetAvg_sub,subsetAvg_sub,subsetAvg_const U r hr,subsetAvg_mul,subsetAvg_mul,M] at L
  have H:=mul_le_mul_of_nonneg_left A Cn
  let a:ℝ:=groupCount p U
  let m:ℝ:=U.card
  let D:ℝ:=6*q*((m+1)*(m+2)*(m+3))/((t:ℝ)*((r:ℝ)+1-(t:ℝ))^2*((a+1)*(a+2)*(a+3)))
  have E:C*(6*((m+1)*(m+2)*(m+3))/(((a+1)*(a+2)*(a+3))*(((r:ℝ)+1)*((r:ℝ)+2)*((r:ℝ)+3))))=
      D*(((r:ℝ)+1)^2/(((r:ℝ)+2)*((r:ℝ)+3))):=by
    dsimp [D,C,a,m];field_simp <;> ring
  have X:0 ≤ D:=by dsimp [D,a,m];positivity
  have Y:((r:ℝ)+1)^2/(((r:ℝ)+2)*((r:ℝ)+3)) ≤ 1:=by
    apply (div_le_one (by positivity)).mpr
    nlinarith only [show 0 ≤ (r:ℝ) by positivity]
  have Z:=mul_le_mul_of_nonneg_left Y X
  rw [mul_one] at Z
  change C*subsetAvg U r _ ≤ C*(6*((m+1)*(m+2)*(m+3))/(((a+1)*(a+2)*(a+3))*(((r:ℝ)+1)*((r:ℝ)+2)*((r:ℝ)+3)))) at H
  rw [E] at H
  have E2:(1/(t:ℝ))*(a/m)=a/((t:ℝ)*m):=by ring
  change q-C*subsetAvg U r _-(1/(t:ℝ))*(a/m) ≤ _ at L
  rw [E2] at L
  change q-D-a/((t:ℝ)*m) ≤ _
  linarith only [L,H,Z]

#print axioms group_min_cubic_high
#print axioms inverse_count_cube_average_le
#print axioms groupGap_avg_cubic_high
end
end HeterogeneousSure
end OrderValue
