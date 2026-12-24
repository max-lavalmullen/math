import MathProofs.OrderValueUniformFourthMargin
namespace OrderValue
open Set Filter Topology
noncomputable section

theorem fourth_uniform_revealed (A B C:ℝ→ℝ→ℝ)(r:ℝ)
    (lip:∀ᶠ e in 𝓝[>] (0:ℝ), (∀ x y,|A e x-A e y|≤|x-y|) ∧
      (∀ x y,|B e x-B e y|≤|x-y|) ∧ (∀ x y,|C e x-C e y|≤|x-y|))
    (panel:∀ᶠ e in 𝓝[>] (0:ℝ),∀ i,0≤fourPanel (A e) (B e) (C e) i)
    (f:ℝ→ℝ)(hf:FourthProfile f)
    (rf:Tendsto (fun e=>r4F (A e) (B e) (C e) (jointStageD f e)) (𝓝[>] (0:ℝ)) (𝓝 r)):
    ∀ δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       |r4F (A e) (B e) (C e) (jointStageD g e)-r|<δ:=by
  intro δ hd
  have E:Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [Metric.tendsto_nhds.mp rf (δ/2) (by positivity),E.eventually_lt_const (show 0<δ/2 by positivity),
    lip,panel,self_mem_nhdsWithin] with e hR he hl hp ep
  have epos:0<e:=ep
  intro g hg
  have pp:∀ i,|jointStageD g e (fourPanel (A e) (B e) (C e) i)-jointStageD f e (fourPanel (A e) (B e) (C e) i)|≤e:=by
    intro i
    let x:=fourPanel (A e) (B e) (C e) i
    have H:0≤x:=hp i
    have g0:=hg.2.2.2.1 x H
    have f0:=hf.2.2.2.1 x H
    have g1:g x≤1:=by rw [←hg.2.1];exact hg.2.2.1 H
    have f1:f x≤1:=by rw [←hf.2.1];exact hf.2.2.1 H
    have I:|g x-f x|≤1:=abs_le.mpr ⟨by linarith only [g0,f1],by linarith only [g1,f0]⟩
    change |jointStageD g e x-jointStageD f e x|≤e
    have Eq:jointStageD g e x-jointStageD f e x=e*(g x-f x):=by unfold jointStageD;ring
    rw [Eq,abs_mul,abs_of_pos epos]
    nlinarith only [mul_le_mul_of_nonneg_left I epos.le]
  have zero:|jointStageD g e 0-jointStageD f e 0|≤e:=by simp [jointStageD,hg.2.1,hf.2.1,epos.le]
  obtain ⟨_,H⟩:=fourth_panel_error_bound (A e) (B e) (C e) (jointStageD g e) (jointStageD f e) e epos.le hl.1 hl.2.1 hl.2.2 zero pp
  rw [Real.dist_eq] at hR
  calc
    |r4F (A e) (B e) (C e) (jointStageD g e)-r|=
      |(r4F (A e) (B e) (C e) (jointStageD g e)-r4F (A e) (B e) (C e) (jointStageD f e))+
        (r4F (A e) (B e) (C e) (jointStageD f e)-r)|:=by congr 1;ring
    _≤_:=abs_add_le _ _
    _<δ:=by linarith only [H,hR,he]

/-- Uniform sharp lower first-order ratio control from the uniform additive gap
and revealed-value limits. -/
theorem ratio_from_uniform_gap (H R:ℝ→(ℝ→ℝ)→ℝ)(rho m r:ℝ)(rp:0<r)
    (gap:∀ δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→m-δ≤(H e g-rho*R e g)/e)
    (rv:∀ δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→|R e g-r|<δ):
    ∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
      0<R e g ∧ m/r-η≤(H e g/R e g-rho)/e:=by
  intro η ηp
  let L:=m/r-η
  let δ:=min (r/2) (η*r/(2*(1+|L|)))
  have d0:0<δ:=lt_min (by positivity) (by positivity)
  have D:δ*(1+|L|)≤η*r/2:=by
    have B:δ≤η*r/(2*(1+|L|)):=min_le_right _ _
    have P:0<2*(1+|L|):=by positivity
    have Q:δ*(2*(1+|L|))≤η*r:=(le_div_iff₀ P).mp B
    nlinarith only [Q]
  filter_upwards [gap δ d0,rv δ d0,self_mem_nhdsWithin] with e hG hR he
  intro g hg
  have ep:0<e:=he
  have Dg:=hG g hg
  have Rg:=hR g hg
  have rpos:0<R e g:=by linarith only [(abs_lt.mp Rg).1,show δ≤r/2 from min_le_left _ _,rp]
  have J:L*(R e g-r)≤|L| *δ:=by
    calc
      L*(R e g-r)≤|L*(R e g-r)| :=le_abs_self _
      _=|L| *|R e g-r|:=abs_mul _ _
      _≤|L| *δ:=mul_le_mul_of_nonneg_left Rg.le (abs_nonneg L)
  have Lr:L*r=m-η*r:=by dsimp [L];field_simp;ring
  have LR:L*R e g≤m-δ:=by nlinarith only [J,D,Lr,mul_pos ηp rp]
  refine ⟨rpos,?_⟩
  change L≤(H e g/R e g-rho)/e
  apply (le_div_iff₀ ep).mpr
  have G: (m-δ)*e≤H e g-rho*R e g:=(le_div_iff₀ ep).mp Dg
  have W:=mul_le_mul_of_nonneg_right LR ep.le
  have F:L*e+rho≤H e g/R e g:=(le_div_iff₀ rpos).mpr (by nlinarith only [G,W])
  linarith only [F]

#print axioms fourth_uniform_revealed
#print axioms ratio_from_uniform_gap
end
end OrderValue
