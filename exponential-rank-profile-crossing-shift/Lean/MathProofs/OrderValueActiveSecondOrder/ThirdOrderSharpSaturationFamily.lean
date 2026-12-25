import MathProofs.OrderValueActiveSecondOrder.ThirdOrderSaturation
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderMidRank
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderBudgetLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem exact_sharp_saturation_family (m:ℕ  →  ℕ)(z w δ lam:ℕ  →  ℝ)(b K l:ℝ)
    (Q:∀ n,ExactThirdOrderData (m n) (z n) b (δ n) K (lam n))
    (bp:0<b)(b2:b^2=2/5)
    (hw:Tendsto w atTop atTop)
    (hm:∀ᶠ n in atTop,w n^2=z n ∧ z n^2=(m n:ℝ))
    (hlam:Tendsto lam atTop (𝓝 (2/5)))
    (hδ:Tendsto δ atTop (𝓝 (2*b/5)))
    (hl:Tendsto (fun n=>w n*(δ n-2*b/5)) atTop (𝓝 l)):
    l=4/(5*Real.sqrt b)  → 
    Tendsto (fun n=>(Q n).A/w n) atTop (𝓝 (1/(2*Real.sqrt b))) ∧
    Tendsto (fun n=>(Q n).D/w n^5) atTop (𝓝 (1/(2*b^2*Real.sqrt b))) ∧
    Tendsto (fun n=>w n^3*(Q n).q) atTop (𝓝 (5/(2*Real.sqrt b))) ∧
    Tendsto (fun n=>w n*((Q n).t/z n-b)^2/(2*((Q n).t/z n))) atTop (𝓝 0):=by
  intro hsharp
  let S n:=δ n*((5/2)*(((m n:ℝ)+1)*((m n:ℝ)+2))/(m n:ℝ)^2+90*K/z n)-b
  have hS:Tendsto (fun n=>w n*S n) atTop (𝓝 (5/2*l)):=
    scalar_scaled_budget_limit w z δ (fun n=>(m n:ℝ)) b K l hw hm hδ hl
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have wp:∀ᶠ n in atTop,0<w n:=hw.eventually (eventually_gt_atTop 0)
  have hS0:Tendsto S atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>w n*S n*(w n)⁻¹) atTop (𝓝 0) by simpa using hS.mul W).congr'
    filter_upwards [wp] with n H
    field_simp
  have zp:∀ᶠ n in atTop,0<z n:=by filter_upwards [wp,hm] with n H J;rw [←J.1];positivity
  have lp:∀ᶠ n in atTop,1/5  ≤  lam n:=(hlam.eventually_const_lt (show (1/5:ℝ)<2/5 by norm_num)).mono fun _ H=>H.le
  let t (n:ℕ):ℕ:=(Q n).t
  have ht:Tendsto (fun n=>(t n:ℝ)/z n) atTop (𝓝 b):=by
    apply crossing_scale_limit _ S b bp hS0
    filter_upwards [zp,lp] with n J L
    have tp:0<(t n:ℝ):=by exact_mod_cast (show 0<t n by exact (Q n).tpos)
    have A:0  ≤  (Q n).A/z n:=div_nonneg (Q n).An J.le
    have B:0  ≤  lam n*z n*(Q n).q:=mul_nonneg (mul_nonneg (by linarith) J.le) (Q n).qn
    have D:0  ≤  lam n*((Q n).D/z n^3):=mul_nonneg (by linarith) (div_nonneg (Q n).Dn (pow_nonneg J.le _))
    exact ⟨div_pos tp J,by have H:=(Q n).bound;change _  ≤  S n at H;linarith only [H,A,B,D]⟩
  have ranks:=eventual_midpoint m w z t b hw hm ht
  let V:=max 1 (5/2*l+1)
  have Vp:0<V:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have VL:5/2*l<V:=by linarith [le_max_right 1 (5/2*l+1)]
  have gammaT:=exact_sharp_intensity_family m z w δ lam b K l Q bp b2 hw hm hlam hδ hl hsharp
  let a n:ℝ:=(Q n).A/w n
  let d n:ℝ:=(Q n).D/w n^5
  let q n:ℝ:=w n^3*(Q n).q
  let r n:ℝ:=w n*((Q n).t/z n-b)^2/(2*((Q n).t/z n))
  let target:ℝ×ℝ×ℝ×ℝ:=(1/(2*Real.sqrt b),1/(2*b^2*Real.sqrt b),5/(2*Real.sqrt b),0)
  let v n:ℝ×ℝ×ℝ×ℝ:=(a n,d n,q n,r n)
  have Budget:∀ᶠ n in atTop,a n+lam n*q n+lam n*d n+r n ≤ w n*S n:=by
    filter_upwards [wp,zp,hm] with n H J M
    exact scaled_four_budget (m n) (z n) (w n) b (δ n) K (lam n) (Q n) H J M.1
  have pos:∀ᶠ n in atTop,0 ≤ a n ∧ 0 ≤ d n ∧ 0 ≤ q n ∧ 0 ≤ r n:=by
    filter_upwards [wp,zp] with n H J
    have tp:0<((Q n).t:ℝ):=by exact_mod_cast (show 0<(Q n).t by exact (Q n).tpos)
    exact ⟨div_nonneg (Q n).An H.le,div_nonneg (Q n).Dn (pow_nonneg H.le _),
      mul_nonneg (pow_nonneg H.le _) (Q n).qn,by dsimp [r];positivity⟩
  let I:Set ℝ:=Set.Icc 0 (5*V)
  let C:Set (ℝ×ℝ×ℝ×ℝ):=I×ˢ(I×ˢ(I×ˢ I))
  have Cc:IsCompact C:=isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have CB:∀ᶠ n in atTop,v n∈C:=by
    filter_upwards [Budget,pos,lp,hS.eventually_lt_const VL] with n B P L H
    obtain ⟨an,dn,qn,rn⟩:=P
    have D:=mul_le_mul_of_nonneg_right L dn
    have Q0:=mul_le_mul_of_nonneg_right L qn
    have a1:a n ≤ 5*V:=by linarith only [B,H,an,dn,qn,rn,D,Q0,Vp]
    have d1:d n ≤ 5*V:=by linarith only [B,H,an,dn,qn,rn,D,Q0]
    have q1:q n ≤ 5*V:=by linarith only [B,H,an,dn,qn,rn,D,Q0]
    have r1:r n ≤ 5*V:=by linarith only [B,H,an,dn,qn,rn,D,Q0,Vp]
    exact ⟨⟨an,a1⟩,⟨⟨dn,d1⟩,⟨⟨qn,q1⟩,⟨rn,r1⟩⟩⟩⟩
  have unique (φ:ℕ → ℕ)(φm:StrictMono φ)(u:ℝ×ℝ×ℝ×ℝ)
      (uT:Tendsto (v∘φ) atTop (𝓝 u)):u=target:=by
    have φT:=φm.tendsto_atTop
    have aT:Tendsto (a∘φ) atTop (𝓝 u.1):=by simpa [v,Function.comp_def] using ((continuous_fst).tendsto u).comp uT
    have dT:Tendsto (d∘φ) atTop (𝓝 u.2.1):=by simpa [v,Function.comp_def] using ((continuous_fst.comp continuous_snd).tendsto u).comp uT
    have qT:Tendsto (q∘φ) atTop (𝓝 u.2.2.1):=by simpa [v,Function.comp_def] using ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto u).comp uT
    have rT:Tendsto (r∘φ) atTop (𝓝 u.2.2.2):=by simpa [v,Function.comp_def] using ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto u).comp uT
    let γ:=1/Real.sqrt b
    have gp:0<γ:=one_div_pos.mpr (Real.sqrt_pos.mpr bp)
    have H:=exact_profile_component_bounds (m∘φ) (z∘φ) (w∘φ) (δ∘φ) (lam∘φ) b K l γ (fun n=>Q (φ n))
      bp b2 gp.le (hw.comp φT) (φT.eventually hm) (hlam.comp φT) (hS.comp φT) (ht.comp φT)
      (gammaT.comp φT) (φT.eventually ranks) u.1 u.2.1 aT dT
    obtain ⟨AA,DD⟩:=component_at_infty b γ u.1 u.2.1 bp gp H
    have sp:0<Real.sqrt b:=Real.sqrt_pos.mpr bp
    have sq:(Real.sqrt b)^2=b:=Real.sq_sqrt bp.le
    have A0:1/(2*Real.sqrt b) ≤ u.1:=by
      convert AA using 1
      dsimp [γ];field_simp [sp.ne',bp.ne'] <;> nlinarith only [sq,congrArg (fun x:ℝ=>2*b^2*x) sq]
    have D0:1/(2*b^2*Real.sqrt b) ≤ u.2.1:=by
      convert DD using 1
      dsimp [γ];field_simp [sp.ne',bp.ne'] <;> nlinarith only [sq,congrArg (fun x:ℝ=>2*b^2*x) sq]
    have Q0:5/(2*Real.sqrt b) ≤ u.2.2.1:=by
      have YT:=gammaT.comp φT
      have J:∀ᶠ n in atTop,(5/2)*(w (φ n)^3*(Q (φ n)).Y) ≤ q (φ n):=by
        filter_upwards [φT.eventually wp] with n H
        dsimp [q]
        nlinarith only [mul_le_mul_of_nonneg_left (Q (φ n)).Ycost (pow_nonneg H.le 3)]
      have E:=le_of_tendsto_of_tendsto (tendsto_const_nhds.mul YT) qT J
      convert E using 1
      ring
    have r0:0 ≤ u.2.2.2:=le_of_tendsto_of_tendsto tendsto_const_nhds rT ((φT.eventually pos).mono fun _ H=>H.2.2.2)
    have B_T:Tendsto (fun n=>a (φ n)+lam (φ n)*q (φ n)+lam (φ n)*d (φ n)+r (φ n)) atTop
      (𝓝 (u.1+(2/5)*u.2.2.1+(2/5)*u.2.1+u.2.2.2)):=((aT.add ((hlam.comp φT).mul qT)).add ((hlam.comp φT).mul dT)).add rT
    have B0:=le_of_tendsto_of_tendsto B_T (hS.comp φT) (φT.eventually Budget)
    rw [hsharp] at B0
    have B1:u.1+(2/5)*u.2.2.1+(2/5)*u.2.1+u.2.2.2 ≤ 2/Real.sqrt b:=by convert B0 using 1;ring
    obtain ⟨H1,H2,H3,H4⟩:=four_costs_rigid b u.1 u.2.1 u.2.2.1 u.2.2.2 bp b2 A0 D0 Q0 r0 B1
    exact Prod.ext H1 (Prod.ext H2 (Prod.ext H3 H4))
  have vT:Tendsto v atTop (𝓝 target):=by
    apply Metric.tendsto_atTop.2
    intro ε εp
    by_contra! h
    have Hf:∃ᶠ n in atTop,ε ≤ dist (v n) target:=frequently_atTop.2 h
    let J:Set (ℝ×ℝ×ℝ×ℝ):=C∩{a|ε ≤ dist a target}
    have Jc:IsCompact J:=Cc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have freq:∃ᶠ n in atTop,v n∈J:=(Hf.and_eventually CB).mono fun _ H=>⟨H.2,H.1⟩
    obtain ⟨u,uJ,φ,φm,φL⟩:=Jc.tendsto_subseq' freq
    have R:=unique φ φm u φL
    have E:ε ≤ dist u target:=uJ.2
    rw [R,dist_self] at E
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · simpa [v,target,a] using ((continuous_fst).tendsto target).comp vT
  · simpa [v,target,d] using ((continuous_fst.comp continuous_snd).tendsto target).comp vT
  · simpa [v,target,q] using ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto target).comp vT
  · simpa [v,target,r] using ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto target).comp vT

#print axioms exact_sharp_saturation_family
end
end HeterogeneousSure
end OrderValue
