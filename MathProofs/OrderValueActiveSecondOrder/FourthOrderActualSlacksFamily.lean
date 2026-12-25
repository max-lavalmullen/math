import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualSlacksData
import MathProofs.OrderValueActiveSecondOrder.FourthOrderCertificateLimits
import MathProofs.OrderValueActiveSecondOrder.FourthOrderProfileRigidity
import MathProofs.OrderValueActiveSecondOrder.FourthOrderPhysicalSlacks
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0
theorem actual_exact_fourth_family_slacks {Ω:ℕ  →  Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n  →  ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0  ≤  X n w)
    (N:ℕ  →  ℕ)(v:∀ n,Fin (N n)  →  NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n  →  (v n i:ℝ)  ≤  (v n (b n):ℝ))
    (z w:ℕ  →  ℝ)(β K l:ℝ)(bp:0<β)(β2:β^2=2/5)(Kp:0<K)(Kb:2*β/5<K)
    (hw:Tendsto w atTop atTop)(hwz:∀ᶠ n in atTop,w n^2=z n):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let A n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
    (∀ᶠ n in atTop,z n^2=((A n).card:ℝ) ∧ (A n).Nonempty ∧ 0<revealedOrder (G n))  →  
    Tendsto δ atTop (𝓝 (2*β/5))  → 
    Tendsto (fun n=>w n*(δ n-2*β/5)) atTop (𝓝 l)  → 
    l=4/(5*Real.sqrt β)  → 
    Tendsto (fun n=>w n*(w n*(δ n-2*β/5)-4/(5*Real.sqrt β))) atTop (𝓝 (-12/25)) →
    let d n:=xAvg (F n) (B n) (v n) (A n)
    let baseline n:=max 0 (F n (F n 0)-B n)
    let Y n:=average (fun i=>max 0 (surplus (F n) (B n) (v n i)-baseline n)) (A n)
    Tendsto (fun n=>((A n).card:ℝ)*(base (F n) (B n)/d n-5/2-5/2*Y n/d n)) atTop (𝓝 0) ∧
    Tendsto (fun n=>((A n).card:ℝ)*baseline n/d n) atTop (𝓝 0) ∧
    Tendsto (fun n=>((A n).card:ℝ)*stageDefect (F n) (d n)/d n) atTop (𝓝 0) ∧
    Tendsto (fun n=>((A n).card:ℝ)^2*(hiddenOrder (G n)-hidSet (G n) (insert (b n) (insert (x n) (A n))))/d n) atTop (𝓝 0) ∧
    ∃ k:ℕ,∃ Q4:ℕ→FourthGlobalProfile,
      (∀ n, let i:=k+n
        (Q4 n).valid ∧ (Q4 n).m=(A i).card ∧ 0<d i ∧
        (Q4 n).p=subsetAvg (A i) (Q4 n).t (fun T=>F i (top (v i) T)-B i)/d i ∧
        (Q4 n).Y=Y i/d i ∧ (Q4 n).baseline=baseline i/d i ∧
        (Q4 n).cap=subsetAvg (A i) (A i).card (fun T=>F i (top (v i) T)-B i)/d i ∧
        (Q4 n).price=((A i).card:ℝ)*(1-hiddenOrder (G i)/revealedOrder (G i))) ∧
      Tendsto (fun n=>((Q4 n).v-β)/(Q4 n).u) atTop (𝓝 (Real.sqrt β/β)) ∧
      Tendsto (fun n=>((Q4 n).h-Real.sqrt β)/Real.sqrt (Q4 n).u) atTop (𝓝 0) ∧
      Tendsto (fun n=>(Q4 n).gapSlack) atTop (𝓝 0) ∧
      Tendsto (fun n=>(Q4 n).revSlack) atTop (𝓝 0) ∧
      Tendsto (fun n=>(Q4 n).priceSlack) atTop (𝓝 0):=by
  dsimp only
  intro H hδ hl hsharp sharp4
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let m n:ℕ:=(A n).card
  let G n:=oneRandomStages (F n) (v n) (x n)
  let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
  let lam n:=2/5-K/z n
  let d n:=xAvg (F n) (B n) (v n) (A n)
  let baseline n:=max 0 (F n (F n 0)-B n)
  let Y n:=average (fun i=>max 0 (surplus (F n) (B n) (v n i)-baseline n)) (A n)
  let S n:=δ n*((5/2)*(((m n:ℝ)+1)*((m n:ℝ)+2))/(m n:ℝ)^2+90*K/z n)-β
  have HM:∀ᶠ n in atTop,w n^2=z n ∧ z n^2=(m n:ℝ):=by filter_upwards [hwz,H] with n A B;exact ⟨A,B.1⟩
  have hs:=scalar_scaled_budget_limit w z δ (fun n=>(m n:ℝ)) β K l hw HM hδ hl
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have wp:∀ᶠ n in atTop,0<w n:=hw.eventually (eventually_gt_atTop 0)
  have Z:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>(w n)⁻¹^2) atTop (𝓝 0) by simpa using W.pow 2).congr'
    filter_upwards [HM] with n H;rw [←H.1];ring
  have L:Tendsto lam atTop (𝓝 (2/5:ℝ)):=by
    convert (tendsto_const_nhds (x:=(2/5:ℝ))).sub ((tendsto_const_nhds (x:=K)).mul Z) using 1 <;> simp [lam,div_eq_mul_inv]
  have S0:Tendsto S atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>w n*S n*(w n)⁻¹) atTop (𝓝 0) by simpa [S] using hs.mul W).congr'
    filter_upwards [wp] with n H
    field_simp
  have large:∀ᶠ n in atTop,∃ Q:ExactThirdOrderData (m n) (z n) β (δ n) K (lam n),
      0<d n ∧ Q.q=(base (F n) (B n)-5/2*d n)/d n ∧ Q.baseline=baseline n/d n ∧ Q.Y=Y n/d n ∧
      5/2*Q.Y+3/2*Q.baseline+stageDefect (F n) (d n)/(4*d n) ≤ Q.q ∧
      (0<Q.Y → ∃ A0:FourthGlobalProfile,A0.valid ∧ A0.m=m n ∧ A0.t=Q.t ∧ A0.p=Q.p ∧ A0.Y=Q.Y ∧
        A0.baseline=Q.baseline ∧ A0.cap=Q.pfull ∧ A0.price=(m n:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)) ∧
        A0.p=subsetAvg (A n) A0.t (fun T=>F n (top (v n) T)-B n)/d n ∧
        A0.cap=subsetAvg (A n) (m n) (fun T=>F n (top (v n) T)-B n)/d n ∧
        A0.R=revealedOrder (G n)/d n ∧
        (∑ j∈range (m n),A0.V (j+1))=((m n:ℝ)+1)*((m n:ℝ)+2)*(revealedOrder (G n)-base (F n) (B n))/d n ∧
        (∑ j∈range (m n),A0.g (j+1))=((m n:ℝ)+1)*((m n:ℝ)+2)*(revealedOrder (G n)-hidSet (G n) (insert (b n) (insert (x n) (A n))))/d n):=by
    filter_upwards [H,HM,hδ.eventually_lt_const Kb,wp,
      hw.eventually (eventually_gt_atTop (max 1 (max 20 (5*K)))),L.eventually_const_lt (show (1/5:ℝ)<2/5 by norm_num),
      S0.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n H0 J D wn Wn LP sn
    have zp:0<z n:=by rw [←J.1];positivity
    have Kz:K<z n/5:=by
      have W1:1<w n:=(le_max_left _ _).trans_lt Wn
      have W2:5*K<w n:=(le_max_right 20 (5*K)).trans_lt ((le_max_right 1 _).trans_lt Wn)
      rw [←J.1]
      nlinarith only [W1,W2,mul_pos (sub_pos.mpr W1) wn]
    have big:20<z n:=by
      have W1:20<w n:=(le_max_left 20 (5*K)).trans_lt ((le_max_right 1 _).trans_lt Wn)
      rw [←J.1];nlinarith only [W1,mul_pos (show 0<w n-1 by linarith) wn]
    have small:S n  ≤  lam n*z n/4:=by
      have I:=mul_lt_mul_of_pos_right LP zp
      nlinarith only [I,big,sn]
    change δ n<K at D
    have price0:0≤(m n:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)):=by
      have E:(δ n)<(2/5)*z n:=by linarith only [D,Kb,Kz,zp]
      dsimp [δ] at E
      by_contra! h
      nlinarith only [E,mul_neg_of_pos_of_neg zp h]
    exact actual_integrable_fourth_slacks_data (P n) (X n) (hx n) (ix n) (px n) (v n) (x n) (b n) (bx n) (bounds n)
      (z n) β (δ n) K (lam n) zp J.2 bp β2 Kp D.le Kz (by linarith) le_rfl small le_rfl H0.2.1 H0.2.2 price0
  obtain ⟨N0,N0s⟩:=eventually_atTop.mp large
  let φ (n:ℕ):ℕ:=N0+n
  have φT:Tendsto φ atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n H
    dsimp [φ];omega
  let Q (n:ℕ):ExactThirdOrderData (m (φ n)) (z (φ n)) β (δ (φ n)) K (lam (φ n)):=
    Classical.choose (N0s (φ n) (by dsimp [φ];omega))
  have Qspec (n:ℕ):0<d (φ n) ∧ (Q n).q=(base (F (φ n)) (B (φ n))-5/2*d (φ n))/d (φ n) ∧
      (Q n).baseline=baseline (φ n)/d (φ n) ∧ (Q n).Y=Y (φ n)/d (φ n) ∧
      5/2*(Q n).Y+3/2*(Q n).baseline+stageDefect (F (φ n)) (d (φ n))/(4*d (φ n)) ≤ (Q n).q ∧
      (0<(Q n).Y → ∃ A0:FourthGlobalProfile,A0.valid ∧ A0.m=m (φ n) ∧ A0.t=(Q n).t ∧ A0.p=(Q n).p ∧ A0.Y=(Q n).Y ∧
        A0.baseline=(Q n).baseline ∧ A0.cap=(Q n).pfull ∧ A0.price=(m (φ n):ℝ)*(1-hiddenOrder (G (φ n))/revealedOrder (G (φ n))) ∧
        A0.p=subsetAvg (A (φ n)) A0.t (fun T=>F (φ n) (top (v (φ n)) T)-B (φ n))/d (φ n) ∧
        A0.cap=subsetAvg (A (φ n)) (m (φ n)) (fun T=>F (φ n) (top (v (φ n)) T)-B (φ n))/d (φ n) ∧
        A0.R=revealedOrder (G (φ n))/d (φ n) ∧
        (∑ j∈range (m (φ n)),A0.V (j+1))=((m (φ n):ℝ)+1)*((m (φ n):ℝ)+2)*(revealedOrder (G (φ n))-base (F (φ n)) (B (φ n)))/d (φ n) ∧
        (∑ j∈range (m (φ n)),A0.g (j+1))=((m (φ n):ℝ)+1)*((m (φ n):ℝ)+2)*(revealedOrder (G (φ n))-hidSet (G (φ n)) (insert (b (φ n)) (insert (x (φ n)) (A (φ n)))))/d (φ n)):= 
    Classical.choose_spec (N0s (φ n) (by dsimp [φ];omega))
  have joint:∀ᶠ n in atTop,5/2*(Q n).Y+3/2*(Q n).baseline≤(Q n).q:=by
    exact Eventually.of_forall (fun n=>by
      have E:=(Qspec n).2.2.2.2.1
      have shape:=integrable_stage_shape (P (φ n)) (X (φ n)) (hx (φ n)) (ix (φ n)) (px (φ n))
      have hd:0≤stageDefect (F (φ n)) (d (φ n)):=by unfold stageDefect;dsimp [F] at *;linarith only [shape.upper (d (φ n)) (Qspec n).1.le]
      linarith only [E,div_nonneg hd (mul_nonneg (by norm_num) (Qspec n).1.le : 0≤4*d (φ n))])
  obtain ⟨Tlim,Plim,Caplim,Ylim,Blim,τlim⟩:=fourth_certificate_limits (m∘φ) (z∘φ) (w∘φ) (δ∘φ) (lam∘φ) β K l Q bp β2
    (hw.comp φT) (φT.eventually HM) (L.comp φT) (hδ.comp φT) (hl.comp φT) hsharp joint
  let α:=Real.sqrt β
  have ap:0<α:=Real.sqrt_pos.2 bp
  have posY:∀ᶠ n in atTop,0<(Q n).Y:=by
    filter_upwards [Ylim.eventually_const_lt (show 0<1/Real.sqrt β by positivity),φT.eventually wp] with n H W
    exact pos_of_mul_pos_right H (pow_nonneg W.le 3)
  obtain ⟨N1,N1s⟩:=eventually_atTop.mp posY
  let ψ(n:ℕ):ℕ:=N1+n
  have ψT:Tendsto ψ atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n H
    dsimp [ψ];omega
  let Q4(n:ℕ):FourthGlobalProfile:=Classical.choose ((Qspec (ψ n)).2.2.2.2.2 (N1s (ψ n) (by dsimp [ψ];omega)))
  have Q4spec(n:ℕ): (Q4 n).valid ∧ (Q4 n).m=m (φ (ψ n)) ∧ (Q4 n).t=(Q (ψ n)).t ∧ (Q4 n).p=(Q (ψ n)).p ∧ (Q4 n).Y=(Q (ψ n)).Y ∧
      (Q4 n).baseline=(Q (ψ n)).baseline ∧ (Q4 n).cap=(Q (ψ n)).pfull ∧ (Q4 n).price=(m (φ (ψ n)):ℝ)*(1-hiddenOrder (G (φ (ψ n)))/revealedOrder (G (φ (ψ n)))) ∧
      (Q4 n).p=subsetAvg (A (φ (ψ n))) (Q4 n).t (fun T=>F (φ (ψ n)) (top (v (φ (ψ n))) T)-B (φ (ψ n)))/d (φ (ψ n)) ∧
      (Q4 n).cap=subsetAvg (A (φ (ψ n))) (m (φ (ψ n))) (fun T=>F (φ (ψ n)) (top (v (φ (ψ n))) T)-B (φ (ψ n)))/d (φ (ψ n)) ∧
      (Q4 n).R=revealedOrder (G (φ (ψ n)))/d (φ (ψ n)) ∧
      (∑ j∈range (m (φ (ψ n))),(Q4 n).V (j+1))=((m (φ (ψ n)):ℝ)+1)*((m (φ (ψ n)):ℝ)+2)*(revealedOrder (G (φ (ψ n)))-base (F (φ (ψ n))) (B (φ (ψ n))))/d (φ (ψ n)) ∧
      (∑ j∈range (m (φ (ψ n))),(Q4 n).g (j+1))=((m (φ (ψ n)):ℝ)+1)*((m (φ (ψ n)):ℝ)+2)*(revealedOrder (G (φ (ψ n)))-hidSet (G (φ (ψ n))) (insert (b (φ (ψ n))) (insert (x (φ (ψ n))) (A (φ (ψ n))))))/d (φ (ψ n)):= 
    Classical.choose_spec ((Qspec (ψ n)).2.2.2.2.2 (N1s (ψ n) (by dsimp [ψ];omega)))
  have shiftT:=φT.comp ψT
  have w4:∀ᶠ n in atTop,w (φ (ψ n))^4=(m (φ (ψ n)):ℝ):=by
    filter_upwards [shiftT.eventually HM] with n J
    have J1:w (φ (ψ n))^2=z (φ (ψ n)):=J.1
    have J2:z (φ (ψ n))^2=(m (φ (ψ n)):ℝ):=J.2
    rw [show w (φ (ψ n))^4=(w (φ (ψ n))^2)^2 by ring,J1,J2]
  have mT:Tendsto (fun n=>(Q4 n).m) atTop atTop:=by
    have H:= (tendsto_pow_atTop (by norm_num:4≠0)).comp (hw.comp shiftT)
    have J:Tendsto (fun n=>((Q4 n).m:ℝ)) atTop atTop:=H.congr' (w4.mono fun n E=>by
      change w (φ (ψ n))^4=((Q4 n).m:ℝ)
      rw [E,(Q4spec n).2.1])
    apply tendsto_atTop.2
    intro k
    filter_upwards [J.eventually_ge_atTop (k:ℝ)] with n Hn
    exact_mod_cast Hn
  have wEq:∀ᶠ n in atTop,fourthW (Q4 n).m=w (φ (ψ n)):=by
    filter_upwards [w4,shiftT.eventually wp] with n E W
    have F:=fourthW_pow (Q4 n).m
    have F2:fourthW (Q4 n).m^4=w (φ (ψ n))^4:=by rw [F,(Q4spec n).2.1,←E]
    have P:0≤fourthW (Q4 n).m:=by unfold fourthW;positivity
    have W0:0≤w (φ (ψ n)):=W.le
    exact (pow_left_inj₀ P W0 (by norm_num:4≠0)).mp F2
  have uEq:∀ᶠ n in atTop,(Q4 n).u=(w (φ (ψ n)))⁻¹:=wEq.mono fun n E=>by unfold FourthGlobalProfile.u fourthU;rw [E]
  have Tv:Tendsto (fun n=>(Q4 n).Tbar) atTop (𝓝 β):=by
    apply (Tlim.comp ψT).congr'
    filter_upwards [uEq,shiftT.eventually wp] with n E W
    unfold FourthGlobalProfile.Tbar
    rw [(Q4spec n).2.2.1,E,inv_pow]
    rfl
  have Pv:Tendsto (fun n=>(Q4 n).pbar) atTop (𝓝 (1/β)):=by
    apply (Plim.comp ψT).congr'
    filter_upwards [uEq,shiftT.eventually wp] with n E W
    unfold FourthGlobalProfile.pbar
    rw [(Q4spec n).2.2.2.1,E,inv_pow,div_inv_eq_mul,mul_comm]
    rfl
  have Cv:Tendsto (fun n=>(Q4 n).Mbar) atTop (𝓝 (1/β)):=by
    apply (Caplim.comp ψT).congr'
    filter_upwards [uEq,shiftT.eventually wp] with n E W
    unfold FourthGlobalProfile.Mbar
    rw [(Q4spec n).2.2.2.2.2.2.1,E,inv_pow,div_inv_eq_mul,mul_comm]
    rfl
  have Yv:Tendsto (fun n=>(Q4 n).Ybar) atTop (𝓝 (1/α)):=by
    apply (Ylim.comp ψT).congr'
    filter_upwards [uEq,shiftT.eventually wp] with n E W
    unfold FourthGlobalProfile.Ybar
    rw [(Q4spec n).2.2.2.2.1,E,inv_pow,div_inv_eq_mul,mul_comm]
    rfl
  have Bv:Tendsto (fun n=>(Q4 n).Bbar) atTop (𝓝 0):=by
    apply (Blim.comp ψT).congr'
    filter_upwards [uEq,shiftT.eventually wp] with n E W
    unfold FourthGlobalProfile.Bbar
    rw [(Q4spec n).2.2.2.2.2.1,E,inv_pow,div_inv_eq_mul,mul_comm]
    rfl
  have τv:Tendsto (fun n=>(Q4 n).τ) atTop (𝓝 0):=by
    apply (τlim.comp ψT).congr
    intro n
    unfold FourthGlobalProfile.τ
    rw [(Q4spec n).2.2.2.1,(Q4spec n).2.2.1]
    rfl
  have C4:Tendsto (fun n=>(2/5-(Q4 n).price-(2*β/5)*(Q4 n).u^2-(4/(5*α))*(Q4 n).u^3)/(Q4 n).u^4) atTop (𝓝 (-12/25)):=by
    apply (sharp4.comp shiftT).congr'
    filter_upwards [uEq,shiftT.eventually wp,shiftT.eventually hwz] with n EU W J
    have E:(2/5-(Q4 n).price-(2*β/5)*(Q4 n).u^2-(4/(5*α))*(Q4 n).u^3)/(Q4 n).u^4=
      w (φ (ψ n))*(w (φ (ψ n))*(δ (φ (ψ n))-2*β/5)-4/(5*Real.sqrt β)):=by
      rw [EU,(Q4spec n).2.2.2.2.2.2.2.1]
      dsimp [δ,α,m]
      have J0:w (φ (ψ n))^2=z (φ (ψ n)):=J
      have W0:0<w (φ (ψ n)):=W
      rw [←J0]
      field_simp [W0.ne',show Real.sqrt β≠0 by positivity] <;> ring
    exact E.symm
  obtain ⟨S1,S2⟩:=fourth_profile_family_rigidity Q4 β α bp ap β2 (Real.sq_sqrt bp.le) mT (Eventually.of_forall fun n=>(Q4spec n).1) Pv Yv Bv Cv Tv τv C4
  obtain ⟨Vlim,Hlim,_,_,_⟩:=fourth_family_normalized_limits Q4 β α bp ap (Real.sq_sqrt bp.le) mT (Eventually.of_forall fun n=>(Q4spec n).1) Pv Yv Bv
  have shift0:Tendsto (fun n=>((Q4 n).v-β)/(Q4 n).u-(Q4 n).h/β) atTop (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have R:=Real.continuous_sqrt.continuousAt.tendsto.comp S1
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using R
  have shiftlim:Tendsto (fun n=>((Q4 n).v-β)/(Q4 n).u) atTop (𝓝 (α/β)):=by
    have R:=shift0.add (Hlim.div_const β)
    apply (show Tendsto (fun n=>((Q4 n).v-β)/(Q4 n).u-(Q4 n).h/β+(Q4 n).h/β) atTop (𝓝 (α/β)) by simpa only [zero_add] using R).congr
    intro n;ring
  have heightlim:Tendsto (fun n=>((Q4 n).h-α)/Real.sqrt (Q4 n).u) atTop (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have R:=Real.continuous_sqrt.continuousAt.tendsto.comp S2
    have Upos:∀ᶠ n in atTop,0<(Q4 n).u:=by
      filter_upwards [uEq,shiftT.eventually wp] with n E W
      rw [E];positivity
    have R0:Tendsto (fun n=>Real.sqrt (((Q4 n).h-α)^2/(Q4 n).u)) atTop (𝓝 0):=by simpa only [Real.sqrt_zero,Function.comp_def] using R
    apply R0.congr'
    filter_upwards [Upos] with n H
    simp only [Function.comp_def,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  obtain ⟨GS,RS,PS⟩:=fourth_profile_family_slacks Q4 β α bp ap β2 (Real.sq_sqrt bp.le) mT (Eventually.of_forall fun n=>(Q4spec n).1) Pv Yv Bv Cv Tv τv C4
  let I n:=φ (ψ n)
  let bg n:= (m n:ℝ)*(base (F n) (B n)/d n-5/2-5/2*Y n/d n)
  let bb n:= (m n:ℝ)*baseline n/d n
  let se n:= (m n:ℝ)*stageDefect (F n) (d n)/d n
  let hp n:=hidSet (G n) (insert (b n) (insert (x n) (A n)))
  let ih n:= (m n:ℝ)^2*(hiddenOrder (G n)-hp n)/d n
  have E:∀ᶠ n in atTop,0≤bg (I n) ∧ bg (I n)≤(Q4 n).revSlack ∧
      0≤bb (I n) ∧ bb (I n)≤(2/3)*(Q4 n).revSlack ∧
      0≤se (I n) ∧ se (I n)≤4*(Q4 n).revSlack ∧
      0 ≤ ih (I n) ∧ ih (I n)≤(Q4 n).priceSlack:=by
    filter_upwards [shiftT.eventually H] with n Hn
    obtain ⟨valid,mm,tt,pp,yy,bbb,cc,pr,pl,cl,rL,vL,gL⟩:=Q4spec n
    have dP:0<d (I n):=(Qspec (ψ n)).1
    have yEq:(Q4 n).Y=Y (I n)/d (I n):=yy.trans (Qspec (ψ n)).2.2.2.1
    have bEq:(Q4 n).baseline=baseline (I n)/d (I n):=bbb.trans (Qspec (ψ n)).2.2.1
    have shape:=integrable_stage_shape (P (I n)) (X (I n)) (hx (I n)) (ix (I n)) (px (I n))
    have hd:0≤stageDefect (F (I n)) (d (I n)):=by unfold stageDefect;dsimp [F] at *;linarith only [shape.upper (d (I n)) dP.le]
    have Bud:= (Qspec (ψ n)).2.2.2.2.1
    rw [←yy,←bbb,(Qspec (ψ n)).2.1] at Bud
    have Bud2:5/2*(Q4 n).Y+3/2*(baseline (I n)/d (I n))+stageDefect (F (I n)) (d (I n))/(4*d (I n))≤base (F (I n)) (B (I n))/d (I n)-5/2:=by
      rw [←bEq]
      have K:(base (F (I n)) (B (I n))-5/2*d (I n))/d (I n)=base (F (I n)) (B (I n))/d (I n)-5/2:=by field_simp [dP.ne'];ring
      exact Bud.trans_eq K
    have vL1:(∑ j∈range (Q4 n).m,(Q4 n).V (j+1))=(((Q4 n).m:ℝ)+1)*(((Q4 n).m:ℝ)+2)*(revealedOrder (G (I n))-base (F (I n)) (B (I n)))/d (I n):=by rw [mm];exact vL
    have gL1:(∑ j∈range (Q4 n).m,(Q4 n).g (j+1))=(((Q4 n).m:ℝ)+1)*(((Q4 n).m:ℝ)+2)*(revealedOrder (G (I n))-hp (I n))/d (I n):=by rw [mm];exact gL
    have pr1:(Q4 n).price=((Q4 n).m:ℝ)*(1-hiddenOrder (G (I n))/revealedOrder (G (I n))):=by rw [mm];exact pr
    have W:=fourth_physical_slack_bounds (Q4 n) valid (d (I n)) (base (F (I n)) (B (I n))) (baseline (I n)) (stageDefect (F (I n)) (d (I n)))
      (revealedOrder (G (I n))) (hiddenOrder (G (I n))) (hp (I n)) dP Hn.2.2 (by dsimp [baseline];positivity) hd Bud2 rL pr1 vL1 gL1
    dsimp only at W
    rw [mm,yEq] at W
    simpa only [bg,bb,se,ih,I,mul_div_assoc] using W
  have bgT:Tendsto (bg∘I) atTop (𝓝 0):=squeeze_zero' (E.mono fun _ J=>J.1) (E.mono fun _ J=>J.2.1) RS
  have bbT:Tendsto (bb∘I) atTop (𝓝 0):=squeeze_zero' (E.mono fun _ J=>J.2.2.1) (E.mono fun _ J=>J.2.2.2.1) (by simpa using RS.const_mul (2/3:ℝ))
  have seT:Tendsto (se∘I) atTop (𝓝 0):=squeeze_zero' (E.mono fun _ J=>J.2.2.2.2.1) (E.mono fun _ J=>J.2.2.2.2.2.1) (by simpa using RS.const_mul (4:ℝ))
  have ihT:Tendsto (ih∘I) atTop (𝓝 0):=squeeze_zero' (E.mono fun _ J=>J.2.2.2.2.2.2.1) (E.mono fun _ J=>J.2.2.2.2.2.2.2) PS
  have unshift (f:ℕ→ℝ)(h:Tendsto (f∘I) atTop (𝓝 0)):Tendsto f atTop (𝓝 0):=by
    apply (tendsto_add_atTop_iff_nat (f:=f) (N0+N1)).mp
    apply h.congr
    intro n;dsimp [I,φ,ψ,Function.comp_def];congr 1;omega
  refine ⟨unshift bg bgT,unshift bb bbT,unshift se seT,unshift ih ihT,N0+N1,Q4,?_,shiftlim,heightlim,GS,RS,PS⟩
  intro n
  have J:φ (ψ n)=(N0+N1)+n:=by dsimp [φ,ψ];omega
  obtain ⟨valid,mm,tt,pp,yy,bbb,cc,pr,pl,cl,_,_,_⟩:=Q4spec n
  have Hd:0<d (φ (ψ n)):=(Qspec (ψ n)).1
  have Hy:(Q4 n).Y=Y (φ (ψ n))/d (φ (ψ n)):=yy.trans (Qspec (ψ n)).2.2.2.1
  have Hb:(Q4 n).baseline=baseline (φ (ψ n))/d (φ (ψ n)):=bbb.trans (Qspec (ψ n)).2.2.1
  rw [J] at mm Hd Hy Hb pl cl pr
  exact ⟨valid,mm,Hd,pl,Hy,Hb,cl,pr⟩

#print axioms actual_exact_fourth_family_slacks
end
end HeterogeneousSure
end OrderValue
