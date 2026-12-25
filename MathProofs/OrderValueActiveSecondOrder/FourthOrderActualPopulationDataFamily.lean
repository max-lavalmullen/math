import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualMinimalData
import MathProofs.OrderValueActiveSecondOrder.FourthOrderCertificateLimits
import MathProofs.OrderValueActiveSecondOrder.FourthOrderCrossingShift
import MathProofs.OrderValueActiveSecondOrder.FourthOrderExponentialRank
import MathProofs.OrderValueActiveSecondOrder.FourthOrderFullRankProfile
import MathProofs.OrderValueActiveSecondOrder.FourthOrderUniformExpRank
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0
theorem actual_exact_fourth_family_rank_population_data {Ω:ℕ  →  Type*}[∀ n,MeasurableSpace (Ω n)]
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
    ∃ k:ℕ,∃ Q4:ℕ→FourthGlobalProfile,
      (∀ n, let i:=k+n
        (Q4 n).valid ∧ (Q4 n).m=(A i).card ∧ 0<d i ∧
        (Q4 n).p=subsetAvg (A i) (Q4 n).t (fun T=>F i (top (v i) T)-B i)/d i ∧
        (Q4 n).Y=Y i/d i ∧ (Q4 n).baseline=baseline i/d i ∧
        (Q4 n).cap=subsetAvg (A i) (A i).card (fun T=>F i (top (v i) T)-B i)/d i ∧
        (Q4 n).price=((A i).card:ℝ)*(1-hiddenOrder (G i)/revealedOrder (G i)) ∧
        (∀ j:ℕ,(Q4 n).inc j=subsetAvg (A i) (min (j+1) (A i).card) (fun T=>F i (top (v i) T)-B i)/d i) ∧
        (∀ r:ℕ,1≤r → r<(Q4 n).t → (Q4 n).V r<1)) ∧
      Tendsto (fun n=>(Q4 n).pbar) atTop (𝓝 (1/β)) ∧
      Tendsto (fun n=>(Q4 n).Mbar) atTop (𝓝 (1/β)) ∧
      Tendsto (fun n=>(Q4 n).Ybar) atTop (𝓝 (1/Real.sqrt β)) ∧
      Tendsto (fun n=>(Q4 n).Bbar) atTop (𝓝 0) ∧
      Tendsto (fun n=>(Q4 n).τ/(Q4 n).u) atTop (𝓝 (1/(β*Real.sqrt β))) ∧
      Tendsto (fun n=>((Q4 n).Tbar-β)/(Q4 n).u) atTop (𝓝 (2/Real.sqrt β)) ∧
      Tendsto (fun n=>(Q4 n).crossResidual/(Q4 n).p) atTop (𝓝 0) ∧
      (∀ ε:ℝ,0<ε → ∀ᶠ n in atTop,∀ j:ℕ,
        |((Q4 n).p-(Q4 n).inc j)/(Q4 n).p-(1-(Q4 n).ρ)^(j+1)|<ε) ∧
      (∀ ε:ℝ,0<ε → ∀ᶠ n in atTop,∀ j:ℕ,
        |(Q4 n).inc j/(Q4 n).p-(1-Real.exp (-Real.sqrt β*(((j+1:ℕ):ℝ)*(Q4 n).u)))|<ε) ∧
      (∀ j:ℕ→ℕ,∀ s:ℝ,Tendsto (fun n=>((j n+1:ℕ):ℝ)*(Q4 n).u) atTop (𝓝 s) →
        Tendsto (fun n=>(Q4 n).inc (j n)/(Q4 n).p) atTop (𝓝 (1-Real.exp (-Real.sqrt β*s)))):=by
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
        (∀ j:ℕ,A0.inc j=subsetAvg (A n) (min (j+1) (m n)) (fun T=>F n (top (v n) T)-B n)/d n) ∧
        (∀ r:ℕ,1≤r → r<A0.t → A0.V r<1)):=by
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
    exact actual_integrable_fourth_minimal_data (P n) (X n) (hx n) (ix n) (px n) (v n) (x n) (b n) (bx n) (bounds n)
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
        (∀ j:ℕ,A0.inc j=subsetAvg (A (φ n)) (min (j+1) (m (φ n))) (fun T=>F (φ n) (top (v (φ n)) T)-B (φ n))/d (φ n)) ∧
        (∀ r:ℕ,1≤r → r<A0.t → A0.V r<1)):= 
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
      (∀ j:ℕ,(Q4 n).inc j=subsetAvg (A (φ (ψ n))) (min (j+1) (m (φ (ψ n)))) (fun T=>F (φ (ψ n)) (top (v (φ (ψ n))) T)-B (φ (ψ n)))/d (φ (ψ n))) ∧
      (∀ r:ℕ,1≤r → r<(Q4 n).t → (Q4 n).V r<1):= 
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
  have Val:∀ᶠ n in atTop,(Q4 n).valid:=Eventually.of_forall fun n=>(Q4spec n).1
  have pre:∀ᶠ n in atTop,∀ r:ℕ,1≤r → r<(Q4 n).t → (Q4 n).V r<1:=by
    exact Eventually.of_forall fun n=>(Q4spec n).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Tshift,Rshift⟩:=fourth_profile_crossing_shift Q4 β α bp ap β2 (Real.sq_sqrt bp.le) mT Val Pv Yv Bv Cv Tv τv C4 pre
  obtain ⟨Cres,_,uniform⟩:=fourth_profile_family_rank_concentration Q4 β α bp ap β2 (Real.sq_sqrt bp.le) mT Val Pv Yv Bv Cv Tv τv C4
  have CapAll:∀ᶠ n in atTop,∀ j:ℕ,(Q4 n).inc j≤(Q4 n).cap:=by
    exact Eventually.of_forall fun n=>by
      obtain ⟨valid,mm,tt,pp,yy,bbb,cc,pr,pl,cl,il,minimal⟩:=Q4spec n
      have mp:0<m (φ (ψ n)):=by rw [←mm];exact valid.1
      have mono:Monotone (Q4 n).inc:=valid.2.2.2.2.1
      have CE:(Q4 n).inc (m (φ (ψ n))-1)=(Q4 n).cap:=by
        rw [il,cl,show min (m (φ (ψ n))-1+1) (m (φ (ψ n)))=m (φ (ψ n)) by omega]
      intro j
      by_cases hj:j<m (φ (ψ n))
      · rw [←CE];exact mono (by omega)
      · rw [il,cl,min_eq_right (by omega)]
  have Full:=fourth_profile_uniform_all_ranks Q4 β α bp ap (Real.sq_sqrt bp.le) mT Val Pv Yv Bv Cv Tv CapAll uniform
  obtain ⟨_,_,_,_,ρlim⟩:=fourth_family_normalized_limits Q4 β α bp ap (Real.sq_sqrt bp.le) mT Val Pv Yv Bv
  have UL:=fourthU_limit.comp mT
  have up:∀ᶠ n in atTop,0<(Q4 n).u:=by
    filter_upwards [Val] with n H
    unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q4 n).m H.1;positivity
  have rho0:Tendsto (fun n=>(Q4 n).ρ) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>(Q4 n).ρ/(Q4 n).u*(Q4 n).u) atTop (𝓝 0) by simpa using ρlim.mul UL).congr'
    filter_upwards [up] with n U
    field_simp [U.ne']
  have Rb:∀ᶠ n in atTop,0≤(Q4 n).ρ ∧ (Q4 n).ρ<1:=by
    filter_upwards [Val,rho0.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n H L
    obtain ⟨_,_,_,_,_,_,_,_,_,Yp,_,_,Pp,_,_⟩:=H
    exact ⟨div_nonneg Yp.le Pp.le,L⟩
  have EG:=uniform_geometric_exp_limit (fun n=>(Q4 n).u) (fun n=>(Q4 n).ρ) α ap UL ρlim up Rb
  have EU:∀ ε:ℝ,0<ε → ∀ᶠ n in atTop,∀ j:ℕ,
        |(Q4 n).inc j/(Q4 n).p-(1-Real.exp (-α*(((j+1:ℕ):ℝ)*(Q4 n).u)))|<ε:=by
    intro ε ep
    filter_upwards [Val,Full (ε/2) (by linarith),EG (ε/2) (by linarith)] with n H L G
    intro j
    have pp:0<(Q4 n).p:=H.2.2.2.2.2.2.2.2.1
    have LL:=L j
    have GG:=G (j+1)
    let A:=((Q4 n).p-(Q4 n).inc j)/(Q4 n).p
    let B:=(1-(Q4 n).ρ)^(j+1)
    let C:=Real.exp (-α*(((j+1:ℕ):ℝ)*(Q4 n).u))
    have I: (Q4 n).inc j/(Q4 n).p-(1-C)=-((A-B)+(B-C)):=by dsimp [A];field_simp [pp.ne'];ring
    change |(Q4 n).inc j/(Q4 n).p-(1-C)|<ε
    rw [I,abs_neg]
    exact (abs_add_le (A-B) (B-C)).trans_lt (by linarith only [LL,GG])
  have Ex:∀ j:ℕ→ℕ,∀ s:ℝ,Tendsto (fun n=>((j n+1:ℕ):ℝ)*(Q4 n).u) atTop (𝓝 s) →
        Tendsto (fun n=>(Q4 n).inc (j n)/(Q4 n).p) atTop (𝓝 (1-Real.exp (-Real.sqrt β*s))):=by
    intro j s J
    exact fourth_profile_exponential_rank Q4 β α bp ap (Real.sq_sqrt bp.le) mT Val Pv Yv Bv uniform j s J
  refine ⟨N0+N1,Q4,?_,Pv,Cv,Yv,Bv,Tshift,Rshift,Cres,Full,EU,Ex⟩
  intro n
  have J:φ (ψ n)=(N0+N1)+n:=by dsimp [φ,ψ];omega
  obtain ⟨valid,mm,tt,pp,yy,bbb,cc,pr,pl,cl,il,minimal⟩:=Q4spec n
  have Hd:0<d (φ (ψ n)):=(Qspec (ψ n)).1
  have Hy:(Q4 n).Y=Y (φ (ψ n))/d (φ (ψ n)):=yy.trans (Qspec (ψ n)).2.2.2.1
  have Hb:(Q4 n).baseline=baseline (φ (ψ n))/d (φ (ψ n)):=bbb.trans (Qspec (ψ n)).2.2.1
  rw [J] at mm Hd Hy Hb pl cl pr il
  exact ⟨valid,mm,Hd,pl,Hy,Hb,cl,pr,il,minimal⟩

#print axioms actual_exact_fourth_family_rank_population_data
end
end HeterogeneousSure
end OrderValue
