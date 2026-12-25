import MathProofs.OrderValueActiveSecondOrder.ProfileRigidity
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderWeightedSlack
import MathProofs.OrderValueActiveSecondOrder.RankShapeFromSlacks
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/-- The three independent sources of slack in the second-order argument:
missed hidden-gap sum, excess revealed-gap sum, and base-price excess. -/
def WeightedRankSlackConclusion (g v:ℕ→ℝ)(x C z b δ K lam:ℝ)(m:ℕ):Prop :=
  0<x ∧ ∃ t:ℕ, 1≤t ∧ t≤m ∧ x≤v t ∧ (∀ r:ℕ,1≤r → r<t → v r<x) ∧
    let n:ℝ:=m
    let N:ℝ:=(n+1)*(n+2)
    let A:ℝ:=n+1-(t:ℝ)/2-(∑ j∈range m,g (j+1))/x
    let B:ℝ:=(∑ j∈range m,v (j+1))/x-(n*(n+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)
    let e:ℝ:=C-5/2*x
    let S:ℝ:=δ*((5/2)*N/n^2+90*K/z)-b
    0≤A ∧ 0≤B ∧ 0≤e ∧ 0≤S ∧
      (A/z+lam*z*(e/x)+lam*(B/z^3)+((t:ℝ)/z-b)^2/(2*((t:ℝ)/z))≤S) ∧
      (∀ r:ℕ,1≤r → r<t → |v r/x-(r:ℝ)/(t:ℝ)|≤1/((t:ℝ)-1)+2*A/((r:ℝ)+1)) ∧
      (∀ r:ℕ,t≤r → r≤m → (r:ℝ)≤n/2 → |v r/x-(r:ℝ)/(t:ℝ)|≤4*(r:ℝ)*B/n^2)

set_option maxHeartbeats 1000000 in
theorem profile_weighted_slack_rigidity (g v:ℕ→ℝ)(x R H C z b δ K lam:ℝ)(m:ℕ)(hm:1≤m)
    (hx:0≤x)(hR:0<R)(base:5/2*x≤C)(hz:0<z)(hz2:z^2=(m:ℝ))(hb:b^2=2/5)
    (hK:0<K)(hδK:δ≤K)(large:K<z/5)(lamn:0≤lam)(lamL:lam≤2/5-K/z)
    (hδ:z*(2/5-(m:ℝ)*(1-H/R))≤δ)
    (gc:∀ r:ℕ,1≤r → r≤m → g r≤x)(gv:∀ r:ℕ,1≤r → r≤m → g r≤v r)
    (vn:∀ r:ℕ,1≤r → r≤m → 0≤v r)
    (rank:∀ r s:ℕ,1≤r → r≤s → s≤m → (s:ℝ)*v r≤(r:ℝ)*v s)
    (D:((m:ℝ)+1)*((m:ℝ)+2)*(R-H)=∑ j∈range m,g (j+1))
    (E:((m:ℝ)+1)*((m:ℝ)+2)*(R-C)=∑ j∈range m,v (j+1)):
    WeightedRankSlackConclusion g v x C z b δ K lam m:=by
  obtain ⟨xp,t,ht,htm,vt,pre,_,_,_,_⟩:=profile_crossing_rigidity g v x R H C z b δ K m hm hx hR base hz hz2 hb hK hδK large hδ gc gv vn rank D E
  let n:ℝ:=m
  let T:ℝ:=n+1-(t:ℝ)/2
  let N:ℝ:=(n+1)*(n+2)
  let V:ℝ:=n*(n+1)/(2*(t:ℝ))-((t:ℝ)-1)/2
  let Q:ℝ:=5/2*N+n*(n+1)/(2*(t:ℝ))-((t:ℝ)-1)/2
  let A:ℝ:=T-(∑ j∈range m,g (j+1))/x
  let B:ℝ:=(∑ j∈range m,v (j+1))/x-V
  let e:ℝ:=C-5/2*x
  let W:ℝ:=N*(e/x)+B
  let S:ℝ:=δ*((5/2)*N/n^2+90*K/z)-b
  have n1:1≤n:=by dsimp [n];exact_mod_cast hm
  have t1:1≤(t:ℝ):=by exact_mod_cast ht
  have tm:(t:ℝ)≤n:=by dsimp [n];exact_mod_cast htm
  have tp:0<(t:ℝ):=by linarith
  have np:0<n:=by linarith
  have Np:0<N:=by dsimp [N];positivity
  have en:0≤e:=by dsimp [e];linarith
  obtain ⟨U,J⟩:=crossing_rank_sums g v x m t hm ht htm hx gc gv vn rank vt (fun r rp rt=>(pre r rp rt).le)
  have An:0≤A:=by
    dsimp [A]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ xp).mpr
    exact U
  have Bn:0≤B:=by
    dsimp [B]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ xp).mpr
    have I: V*x=x/(t:ℝ)*(n*(n+1)-((t:ℝ)-1)*(t:ℝ))/2:=by dsimp [V];field_simp <;> ring
    rw [I];exact J
  have Wn:0≤W:=by dsimp [W];positivity
  have ID:N*(R-H)=x*(T-A):=by
    rw [D];dsimp [A];field_simp <;> ring
  have IE:N*R=x*(Q+W):=by
    change N*(R-C)=_ at E
    dsimp [Q,W,e,B,V];rw [←E];field_simp <;> ring
  have L:2/5-δ/z≤n*(1-H/R):=by
    have Z:2/5-n*(1-H/R)≤δ/z:=(le_div_iff₀ hz).mpr (by nlinarith only [hδ])
    linarith
  have h:(2/5-δ/z)*(Q+W)≤n*(T-A):=by
    have I:=mul_le_mul_of_nonneg_right L (show 0≤N*R by positivity)
    have EE:n*(1-H/R)*(N*R)=n*(N*(R-H)):=by field_simp <;> ring
    rw [EE,ID,IE] at I
    apply (mul_le_mul_right xp).mp
    nlinarith only [I]
  have result:=crossing_weighted_slack_budget n (t:ℝ) z b δ K A W lam n1 t1 tm hz hz2 hb hK hδK large An Wn lamn lamL h
  change 0<δ ∧ 0≤S ∧ _ at result
  have Nz:n^2≤N:=by dsimp [N];nlinarith
  have C0:0≤e/x:=by positivity
  have Z:lam*z*(e/x)+lam*(B/z^3)≤lam*(W/z^3):=by
    have I:=mul_le_mul_of_nonneg_right Nz C0
    have J:z^4*(e/x)+B≤W:=by
      dsimp [W]
      have nz : z^2=n := hz2
      rw [←nz] at I
      nlinarith only [I]
    have Z':lam*z*(e/x)+lam*(B/z^3)=lam*((z^4*(e/x)+B)/z^3):=by field_simp <;> ring
    rw [Z'];exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right J (by positivity)) lamn
  have shapes:=rank_shape_from_slacks g v x m t hm ht htm xp gc gv vn rank vt pre
  refine ⟨xp,t,ht,htm,vt,pre,An,Bn,en,result.2.1,?_,shapes.1,shapes.2⟩
  linarith only [result.2.2,Z]

#print axioms profile_weighted_slack_rigidity
end
end HeterogeneousSure
end OrderValue
