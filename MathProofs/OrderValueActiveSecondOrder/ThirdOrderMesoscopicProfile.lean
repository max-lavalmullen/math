import MathProofs.OrderValueActiveSecondOrder.ThirdOrderProfile
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderUncoupled
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem mesoscopic_profile_bound (a g v:ℕ→ℝ)(x yb R H C z b δ K:ℝ)(m:ℕ)(hm:1≤m)
    (hx:0≤x)(hR:0<R)(base:5/2*x≤C)(yb0:0≤yb)(ybE:yb≤2*(C-5/2*x)/3)
    (hz:0<z)(hz2:z^2=(m:ℝ))(bp:0<b)(hb:b^2=2/5)(hK:0<K)(δK:δ≤K)(large:K<z/5)
    (hδ:z*(2/5-(m:ℝ)*(1-H/R))≤δ)
    (gc:∀ r:ℕ,1≤r → r≤m → g r≤x)(gv:∀ r:ℕ,1≤r → r≤m → g r≤v r)
    (vn:∀ r:ℕ,r≤m → 0≤v r)
    (rank:∀ r s:ℕ,1≤r → r≤s → s≤m → (s:ℝ)*v r≤(r:ℝ)*v s)
    (mono:Monotone a)(asum:∀ r≤m,v r=∑ j∈range r,a j)
    (aupper:∀ j:ℕ,j<m → a j≤((j:ℝ)+1)*yb)
    (D:((m:ℝ)+1)*((m:ℝ)+2)*(R-H)=∑ j∈range m,g (j+1))
    (E:((m:ℝ)+1)*((m:ℝ)+2)*(R-C)=∑ j∈range m,v (j+1)):
    ∃ t:ℕ,1≤t ∧ t≤m ∧ 1/(90*K)≤(t:ℝ)/z ∧ (t:ℝ)/z≤36*K ∧
      ((t:ℝ)/z-b)^2≤72*K*(δ*((5/2)*(((m:ℝ)+1)*((m:ℝ)+2))/(m:ℝ)^2+90*K/z)-b) ∧
      ∀ k:ℕ,k≤t → (((m:ℝ)-(t:ℝ))*((m:ℝ)-(t:ℝ)+1)/2)*(k:ℝ)*((k:ℝ)+1)≤3*z^4*(t:ℝ) →
        (((m:ℝ)-(t:ℝ))*((m:ℝ)-(t:ℝ)+1)/2)*(k:ℝ)/(5*z^3*(t:ℝ)^2)≤
          δ*((5/2)*(((m:ℝ)+1)*((m:ℝ)+2))/(m:ℝ)^2+90*K/z)-b:=by
  have vg:∀ r:ℕ,1≤r → r≤m → 0≤v r:=fun r _ rm=>vn r rm
  obtain ⟨xp,t,ht,htm,vt,pre,_,vlo,vhi,sq⟩:=profile_crossing_rigidity g v x R H C z b δ K m hm hx hR base hz hz2 hb hK δK large hδ gc gv vg rank D E
  have slip:=profile_slack_rigidity g v x R H C z b δ K m hm hx hR base hz hz2 hb hK δK large hδ gc gv vg rank D E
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
  let S:ℝ:=δ*((5/2)*N/n^2+90*K/z)-b
  simp only [mul_one] at Bud
  change 0≤A ∧ 0≤B ∧ 0≤e ∧ 0≤S ∧ _ at Bud
  obtain ⟨An,Bn,en,Sn,Joint,_,_⟩:=Bud
  refine ⟨t,ht,htm,vlo,vhi,sq,?_⟩
  intro k kt meso
  have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have kp0:0≤(k:ℝ):=by positivity
  have ktR:(k:ℝ)≤(t:ℝ):=by exact_mod_cast kt
  have tmR:(t:ℝ)≤n:=by dsimp [n];exact_mod_cast htm
  by_cases k0:k=0
  · simp [k0];dsimp [S,N,n] at Sn;linarith only [Sn]
  have k1:1≤k:=by omega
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
  simpa [S,N,n] using third_order_uncoupled_budget n (t:ℝ) (k:ℝ) z (e/x) (yb/x) (a (t-1)/x) B S mp tp kp0 ktR tmR hz hz2 (by positivity) (by positivity) yq c1 c2 Sbound meso

#print axioms mesoscopic_profile_bound
end
end HeterogeneousSure
end OrderValue
