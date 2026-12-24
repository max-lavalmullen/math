import MathProofs.OrderValueActiveSecondOrder.ThirdOrderProfile
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderSmallBudget
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Beyond the sharp second-order constant, a strictly positive correction
of order m^(-3/4) is necessary. Here z=√m, w=√z. The crude numerical
coefficient is uniform across all profiles satisfying the exact recurrences. -/
theorem universal_third_order_profile (a g v:ℕ→ℝ)(x yb R H C z w b δ:ℝ)(m:ℕ)(hm:1≤m)
    (hx:0≤x)(hR:0<R)(base:5/2*x≤C)(yb0:0≤yb)(ybE:yb≤2*(C-5/2*x)/3)
    (hz:0<z)(hz2:z^2=(m:ℝ))(wlarge:50000≤w)(w2:w^2=z)(bp:0<b)(hb:b^2=2/5)
    (hδ:z*(2/5-(m:ℝ)*(1-H/R))≤δ)
    (gc:∀ r:ℕ,1≤r → r≤m → g r≤x)(gv:∀ r:ℕ,1≤r → r≤m → g r≤v r)
    (vn:∀ r:ℕ,r≤m → 0≤v r)
    (rank:∀ r s:ℕ,1≤r → r≤s → s≤m → (s:ℝ)*v r≤(r:ℝ)*v s)
    (mono:Monotone a)(asum:∀ r≤m,v r=∑ j∈range r,a j)
    (aupper:∀ j:ℕ,j<m → a j≤((j:ℝ)+1)*yb)
    (D:((m:ℝ)+1)*((m:ℝ)+2)*(R-H)=∑ j∈range m,g (j+1))
    (E:((m:ℝ)+1)*((m:ℝ)+2)*(R-C)=∑ j∈range m,v (j+1)):
    2*b/5+1/(1000*w)<δ:=by
  by_contra! hsmall
  have small:=third_order_small_budget (m:ℝ) z w b δ wlarge w2 hz2 bp hb hsmall
  obtain ⟨δ1,z5,Ssmall⟩:=small
  have vg:∀ r:ℕ,1≤r → r≤m → 0≤v r:=fun r _ rm=>vn r rm
  obtain ⟨xp,t,ht,htm,vt,pre,_,vlo,_,sq⟩:=profile_crossing_rigidity g v x R H C z b δ 1 m hm hx hR base hz hz2 hb (by norm_num) δ1 z5 hδ gc gv vg rank D E
  have slip:=profile_slack_rigidity g v x R H C z b δ 1 m hm hx hR base hz hz2 hb (by norm_num) δ1 z5 hδ gc gv vg rank D E
  obtain ⟨_,u,hu,hum,vu,pu,Bud⟩:=slip
  have ut:u=t:=by
    rcases lt_or_ge u t with h|h
    · exact False.elim ((not_lt_of_ge vu) (pre u hu h))
    · rcases lt_or_ge t u with h'|h'
      · exact False.elim ((not_lt_of_ge vt) (pu t ht h'))
      · omega
  subst u
  let n:ℝ:=m
  let N:ℝ:=(n+1)*(n+2)
  let A:ℝ:=n+1-(t:ℝ)/2-(∑ j∈range m,g (j+1))/x
  let B:ℝ:=(∑ j∈range m,v (j+1))/x-(n*(n+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)
  let e:ℝ:=C-5/2*x
  let S:ℝ:=δ*((5/2)*N/n^2+90/z)-b
  simp only [mul_one] at Bud
  change 0≤A ∧ 0≤B ∧ 0≤e ∧ 0≤S ∧ _ at Bud
  obtain ⟨An,Bn,en,Sn,Joint,_,_⟩:=Bud
  have vl:1/90≤(t:ℝ)/z:=by convert vlo using 1;norm_num
  have sq1:((t:ℝ)/z-b)^2≤72*S:=by dsimp [S,N,n];convert sq using 1 <;> ring
  have choose:=third_order_choose_rank (m:ℝ) (t:ℝ) z w b S wlarge w2 hz2 bp hb vl sq1 Ssmall
  let k:=⌊w⌋₊
  obtain ⟨k1,ktR,tz,tm2,klo,khi⟩:=choose
  have kt:k≤t:=by exact_mod_cast ktR
  have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have kp:1≤(k:ℝ):=by exact_mod_cast k1
  have rawcross:=crossing_overslope a x yb t k kt ht k1 (mono) (fun j hj=>aupper j (by have J:=mem_range.mp hj;omega)) (by rw [←asum t htm];exact vt)
  have c1:(k:ℝ)/(t:ℝ)-(yb/x)*((k:ℝ)*((k:ℝ)+1)/2)≤(t:ℝ)*(a (t-1)/x-1/(t:ℝ)):=by
    apply (mul_le_mul_right xp).mp
    have E1:((k:ℝ)/(t:ℝ)-(yb/x)*((k:ℝ)*((k:ℝ)+1)/2))*x=(k:ℝ)*x/(t:ℝ)-yb*((k:ℝ)*((k:ℝ)+1)/2):=by field_simp <;> ring
    have E2:(t:ℝ)*(a (t-1)/x-1/(t:ℝ))*x=(t:ℝ)*(a (t-1)-x/(t:ℝ)):=by field_simp <;> ring
    rw [E1,E2];exact rawcross
  have rawtail:=revealed_overslope_budget a v x m t ht htm mono asum vn vt
  have c2:(n-(t:ℝ))*(n-(t:ℝ)+1)/2*(a (t-1)/x-1/(t:ℝ))≤B:=by
    apply (mul_le_mul_right xp).mp
    have E1:(n-(t:ℝ))*(n-(t:ℝ)+1)/2*(a (t-1)/x-1/(t:ℝ))*x=(n-(t:ℝ))*(n-(t:ℝ)+1)/2*(a (t-1)-x/(t:ℝ)):=by field_simp <;> ring
    have E2:B*x=(∑ j∈range m,v (j+1))-x*(n*(n+1)/(2*(t:ℝ))-((t:ℝ)-1)/2):=by dsimp [B];field_simp <;> ring
    rw [E1,E2];exact rawtail
  have yq:yb/x≤2*(e/x)/3:=by
    have H:=div_le_div_of_nonneg_right ybE xp.le
    change yb/x≤(2*e/3)/x at H
    convert H using 1
    ring
  have Sbound:z*(e/x)/5+B/(5*z^3)≤S:=by
    change A/z+(z/5)*(e/x)+(1/5)*(B/z^3)+((t:ℝ)/z-b)^2/(2*((t:ℝ)/z))≤S at Joint
    have P:0≤A/z:=by positivity
    have Q:0≤((t:ℝ)/z-b)^2/(2*((t:ℝ)/z)):=by positivity
    have E:z/5*(e/x)+(1/5)*(B/z^3)=z*(e/x)/5+B/(5*z^3):=by ring
    linarith only [Joint,P,Q,E]
  have h:=third_order_tradeoff n (t:ℝ) (k:ℝ) z (e/x) (yb/x) (a (t-1)/x) B S mp tp kp ktR tm2 hz hz2 (by positivity) (by positivity) yq Bn c1 c2 Sbound
  have L:=third_order_budget_scale (t:ℝ) (k:ℝ) z w S tp kp hz (by linarith) w2 tz klo khi h
  have I:1/(200*w)<1/(160*w):=by apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr;linarith
  exact (not_lt_of_ge (L.trans Ssmall)) I

#print axioms universal_third_order_profile
end
end HeterogeneousSure
end OrderValue
