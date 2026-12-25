import MathProofs.OrderValueActiveSecondOrder.FourthOrderProfileSlacks
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- The normalized rank slack controls actual base, baseline, stage,
and inactive-label losses, with no restriction on the random law. -/
theorem fourth_physical_slack_bounds (W:FourthGlobalProfile)(valid:W.valid)
    (d B a e R H Hp:ℝ)(dp:0<d)(Rp:0<R)
    (an:0≤a)(en:0≤e)
    (baseBudget:5/2*W.Y+3/2*(a/d)+e/(4*d)≤B/d-5/2)
    (Req:W.R=R/d)
    (priceEq:W.price=(W.m:ℝ)*(1-H/R))
    (Veq:(∑ j∈range W.m,W.V (j+1))=(((W.m:ℝ)+1)*((W.m:ℝ)+2))*(R-B)/d)
    (Geq:(∑ j∈range W.m,W.g (j+1))=(((W.m:ℝ)+1)*((W.m:ℝ)+2))*(R-Hp)/d):
    let m:ℝ:=W.m
    0≤m*(B/d-5/2-5/2*W.Y) ∧ m*(B/d-5/2-5/2*W.Y)≤W.revSlack ∧
    0≤m*a/d ∧ m*a/d≤(2/3)*W.revSlack ∧
    0≤m*e/d ∧ m*e/d≤4*W.revSlack ∧
    0≤m^2*(H-Hp)/d ∧ m^2*(H-Hp)/d≤W.priceSlack:=by
  dsimp only
  let m:ℝ:=W.m
  let N:ℝ:=(m+1)*(m+2)
  have mp:0<m:=by change 0<(W.m:ℝ);exact_mod_cast valid.1
  have Np:0<N:=by dsimp [N];positivity
  have Nm:m^2≤N:=by dsimp [N];nlinarith only [mp]
  obtain ⟨_,tp,tm,peq,mono,veq,_,cross,_,_,_,_,_,_,_,_,_,_,_,_,priceU⟩:=valid
  have J:=rank_revealed_lower W.inc W.V W.m W.t tm tp mono veq cross
  dsimp only at J
  rw [←peq,Veq] at J
  change m*(m+1)*W.p/2-m*(W.p*W.t-1)≤N*(R-B)/d at J
  let q:=B/d-5/2-5/2*W.Y
  have q0:0≤q:=by
    dsimp [q];linarith only [baseBudget,div_nonneg an dp.le,div_nonneg en (show 0≤4*d by positivity)]
  have RS:N*q/m≤W.revSlack:=by
    unfold FourthGlobalProfile.revSlack FourthGlobalProfile.revEnvelope FourthGlobalProfile.τ
    rw [Req]
    change N*q/m≤(N*(R/d)-(N*(5/2+5/2*W.Y)+m*(m+1)*W.p/2-m*(W.p*W.t-1)))/m
    apply div_le_div_of_nonneg_right _ mp.le
    have X:N*(R-B)/d=N*(R/d-B/d):=by ring
    rw [X] at J
    dsimp [q]
    nlinarith only [J]
  have mr:m≤N/m:=(le_div_iff₀ mp).mpr (by simpa only [pow_two] using Nm)
  have Rq:m*q≤W.revSlack:=by
    apply (mul_le_mul_of_nonneg_right mr q0).trans
    convert RS using 1 <;> ring
  have Ka:3/2*(m*a/d)≤m*q:=by
    have Q:3/2*(a/d)≤q:=by dsimp [q];linarith only [baseBudget,div_nonneg en (show 0≤4*d by positivity)]
    have K:=mul_le_mul_of_nonneg_left Q mp.le
    have E:m*(3/2*(a/d))=3/2*(m*a/d):=by ring
    rwa [E] at K
  have Ke:(m*e/d)/4≤m*q:=by
    have Q:e/(4*d)≤q:=by dsimp [q];linarith only [baseBudget,div_nonneg an dp.le]
    have K:=mul_le_mul_of_nonneg_left Q mp.le
    have Eq:m*(e/(4*d))=(m*e/d)/4:=by ring
    rwa [Eq] at K
  have PS:W.priceSlack=N*(H-Hp)/d:=by
    unfold FourthGlobalProfile.priceSlack
    rw [Geq,priceEq,Req]
    change N*(R-Hp)/d-m*(1-H/R)*(m+1)*(m+2)*(R/d)/m=_
    dsimp [N];field_simp [mp.ne',Rp.ne',dp.ne'];ring
  have PS0:0≤W.priceSlack:=by
    have L:W.price*(N*W.R)≤m*(∑ j∈range W.m,W.g (j+1)):=(le_div_iff₀ (mul_pos Np (Req.symm ▸ (div_pos Rp dp)))).mp priceU
    unfold FourthGlobalProfile.priceSlack
    apply sub_nonneg.mpr
    apply (div_le_iff₀ mp).mpr
    dsimp [N,m] at L
    nlinarith only [L]
  have diff0:0≤(H-Hp)/d:=by
    have I:0≤N*((H-Hp)/d):=by rw [←mul_div_assoc,←PS];exact PS0
    exact nonneg_of_mul_nonneg_right I Np
  have I:m^2*(H-Hp)/d≤W.priceSlack:=by
    rw [PS]
    apply div_le_div_of_nonneg_right _ dp.le
    have G:0≤H-Hp:=by simpa using (le_div_iff₀ dp).mp diff0
    exact mul_le_mul_of_nonneg_right Nm G
  exact ⟨mul_nonneg mp.le q0,Rq,by positivity,by linarith only [Ka,Rq],by positivity,by linarith only [Ke,Rq],by
    rw [mul_div_assoc];exact mul_nonneg (sq_nonneg _) diff0,I⟩

#print axioms fourth_physical_slack_bounds
end
end HeterogeneousSure
end OrderValue
