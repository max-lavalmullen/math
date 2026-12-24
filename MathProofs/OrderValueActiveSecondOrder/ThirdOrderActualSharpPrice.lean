import MathProofs.OrderValueActiveSecondOrder.ThirdOrderLinkedData
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderSharpSaturationFamily
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
theorem actual_exact_sharp_price_rigidity {Ω:ℕ  →  Type*}[∀ n,MeasurableSpace (Ω n)]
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
    let d n:=xAvg (F n) (B n) (v n) (A n)
    let baseline n:=max 0 (F n (F n 0)-B n)
    let Y n:=average (fun i=>max 0 (surplus (F n) (B n) (v n i)-baseline n)) (A n)
    (∀ᶠ n in atTop,0<d n) ∧
    Tendsto (fun n=>w n^3*(Y n/d n)) atTop (𝓝 (1/Real.sqrt β)) ∧
    Tendsto (fun n=>w n^3*(baseline n/d n)) atTop (𝓝 0) ∧
    Tendsto (fun n=>w n^3*(stageDefect (F n) (d n)/d n)) atTop (𝓝 0) ∧
    Tendsto (fun n=>w n^3*((base (F n) (B n)-5/2*d n)/d n)) atTop (𝓝 (5/(2*Real.sqrt β))):=by
  dsimp only
  intro H hδ hl hsharp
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
      5/2*Q.Y+3/2*Q.baseline+stageDefect (F n) (d n)/(4*d n) ≤ Q.q:=by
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
    exact actual_integrable_linked_data (P n) (X n) (hx n) (ix n) (px n) (v n) (x n) (b n) (bx n) (bounds n)
      (z n) β (δ n) K (lam n) zp J.2 bp β2 Kp D.le Kz (by linarith) le_rfl small le_rfl H0.2.1 H0.2.2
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
      5/2*(Q n).Y+3/2*(Q n).baseline+stageDefect (F (φ n)) (d (φ n))/(4*d (φ n)) ≤ (Q n).q:=
    Classical.choose_spec (N0s (φ n) (by dsimp [φ];omega))
  have YT:=exact_sharp_intensity_family (m∘φ) (z∘φ) (w∘φ) (δ∘φ) (lam∘φ) β K l Q bp β2
    (hw.comp φT) (φT.eventually HM) (L.comp φT) (hδ.comp φT) (hl.comp φT) hsharp
  have Sat:=exact_sharp_saturation_family (m∘φ) (z∘φ) (w∘φ) (δ∘φ) (lam∘φ) β K l Q bp β2
    (hw.comp φT) (φT.eventually HM) (L.comp φT) (hδ.comp φT) (hl.comp φT) hsharp
  have qT:=Sat.2.2.1
  let G0 n:ℝ:=(w (φ n))^3*((Q n).q-5/2*(Q n).Y)
  have G0T:Tendsto G0 atTop (𝓝 0):=by
    convert qT.sub ((tendsto_const_nhds (x:=(5/2:ℝ))).mul YT) using 1
    · ext n;dsimp [G0,Function.comp_def];ring
    · ring
  have B0T:Tendsto (fun n=>(w (φ n))^3*(Q n).baseline) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (tendsto_const_nhds (x:=(2/3:ℝ))).mul G0T)
    · filter_upwards [φT.eventually wp] with n H
      exact mul_nonneg (pow_nonneg H.le _) (Q n).basen
    · filter_upwards [φT.eventually wp] with n H
      have E:=Qspec n
      have hd:0 ≤ stageDefect (F (φ n)) (d (φ n)):=by
        unfold stageDefect
        have shape:=integrable_stage_shape (P (φ n)) (X (φ n)) (hx (φ n)) (ix (φ n)) (px (φ n))
        dsimp [F] at *
        linarith only [shape.upper (d (φ n)) E.1.le]
      have J:=mul_le_mul_of_nonneg_left E.2.2.2.2 (pow_nonneg H.le 3)
      dsimp [G0]
      nlinarith only [J,mul_nonneg (pow_nonneg H.le 3) (div_nonneg hd (mul_nonneg (by norm_num) E.1.le : 0 ≤ 4*d (φ n)))]
  have M0T:Tendsto (fun n=>(w (φ n))^3*(stageDefect (F (φ n)) (d (φ n))/d (φ n))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul G0T)
    · filter_upwards [φT.eventually wp] with n H
      have hd:0 ≤ stageDefect (F (φ n)) (d (φ n)):=by
        unfold stageDefect
        have shape:=integrable_stage_shape (P (φ n)) (X (φ n)) (hx (φ n)) (ix (φ n)) (px (φ n))
        dsimp [F] at *
        linarith only [shape.upper (d (φ n)) (Qspec n).1.le]
      exact mul_nonneg (pow_nonneg H.le _) (div_nonneg hd (Qspec n).1.le)
    · filter_upwards [φT.eventually wp] with n H
      have J:=mul_le_mul_of_nonneg_left (Qspec n).2.2.2.2 (pow_nonneg H.le 3)
      have V:=mul_nonneg (pow_nonneg H.le 3) (Q n).basen
      dsimp [G0]
      have E:stageDefect (F (φ n)) (d (φ n))/(4*d (φ n))=(stageDefect (F (φ n)) (d (φ n))/d (φ n))/4:=by ring
      rw [E] at J
      nlinarith only [J,V]
  have unshift (f:ℕ→ℝ) (a:ℝ) (H:Tendsto (fun n=>f (φ n)) atTop (𝓝 a)):Tendsto f atTop (𝓝 a):=by
    apply (tendsto_add_atTop_iff_nat N0).1
    simpa only [φ, Nat.add_comm N0] using H
  refine ⟨large.mono (fun n H=>H.choose_spec.1),?_,?_,?_,?_⟩
  · have H:Tendsto (fun n=>(w (φ n))^3*(Y (φ n)/d (φ n))) atTop (𝓝 (1/Real.sqrt β)):=YT.congr (fun n=>by simp only [Function.comp_def,(Qspec n).2.2.2.1])
    exact unshift _ _ H
  · have H:Tendsto (fun n=>(w (φ n))^3*(baseline (φ n)/d (φ n))) atTop (𝓝 0):=B0T.congr (fun n=>by rw [(Qspec n).2.2.1])
    exact unshift _ _ H
  · exact unshift _ _ M0T
  · have H:Tendsto (fun n=>(w (φ n))^3*((base (F (φ n)) (B (φ n))-5/2*d (φ n))/d (φ n))) atTop (𝓝 (5/(2*Real.sqrt β))):=qT.congr (fun n=>by simp only [Function.comp_def,(Qspec n).2.1])
    exact unshift _ _ H

#print axioms actual_exact_sharp_price_rigidity
end
end HeterogeneousSure
end OrderValue
