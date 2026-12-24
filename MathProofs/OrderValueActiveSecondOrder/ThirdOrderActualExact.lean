import MathProofs.OrderValueActiveSecondOrder.ThirdOrderFamilyExact
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderActual
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

/-- All convergent third-order corrections of actual integrable panels
are bounded below by the claimed exact coefficient. -/
theorem actual_exact_convergent {Ω:ℕ → Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n → ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0 ≤ X n w)
    (N:ℕ → ℕ)(v:∀ n,Fin (N n) → NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n → (v n i:ℝ) ≤ (v n (b n):ℝ))
    (z w:ℕ → ℝ)(β K l:ℝ)(bp:0<β)(β2:β^2=2/5)(Kp:0<K)(Kb:2*β/5<K)
    (hw:Tendsto w atTop atTop)(hwz:∀ᶠ n in atTop,w n^2=z n):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let A n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
    (∀ᶠ n in atTop,z n^2=((A n).card:ℝ) ∧ (A n).Nonempty ∧ 0<revealedOrder (G n)) → 
    Tendsto δ atTop (𝓝 (2*β/5)) → 
    Tendsto (fun n=>w n*(δ n-2*β/5)) atTop (𝓝 l) → 4/(5*Real.sqrt β) ≤ l:=by
  dsimp only
  intro H hδ hl
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let m n:ℕ:=(A n).card
  let G n:=oneRandomStages (F n) (v n) (x n)
  let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
  let lam n:=2/5-K/z n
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
  have large:∀ᶠ n in atTop,Nonempty (ExactThirdOrderData (m n) (z n) β (δ n) K (lam n)):=by
    filter_upwards [H,HM,hδ.eventually_lt_const Kb,wp,
      hw.eventually (eventually_gt_atTop (max 1 (max 10 (5*K)))),L.eventually_const_lt (show (1/5:ℝ)<2/5 by norm_num),
      S0.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n H0 J D wn Wn LP sn
    have zp:0<z n:=by rw [←J.1];positivity
    have Kz:K<z n/5:=by
      have W1:1<w n:=(le_max_left _ _).trans_lt Wn
      have W2:5*K<w n:=(le_max_right 10 (5*K)).trans_lt ((le_max_right 1 _).trans_lt Wn)
      rw [←J.1]
      nlinarith only [W1,W2,mul_pos (sub_pos.mpr W1) wn]
    have big:10<z n:=by
      have W1:10<w n:=(le_max_left 10 (5*K)).trans_lt ((le_max_right 1 _).trans_lt Wn)
      rw [←J.1];nlinarith only [W1,mul_pos (show 0<w n-1 by linarith) wn]
    have small:S n ≤ lam n*z n/2:=by
      have I:=mul_lt_mul_of_pos_right LP zp
      nlinarith only [I,big,sn]
    exact actual_integrable_exact_data (P n) (X n) (hx n) (ix n) (px n) (v n) (x n) (b n) (bx n) (bounds n)
      (z n) β (δ n) K (lam n) zp J.2 bp β2 Kp D.le Kz (by linarith) le_rfl small le_rfl H0.2.1 H0.2.2
  obtain ⟨N0,N0s⟩:=eventually_atTop.mp large
  let φ (n:ℕ):ℕ:=N0+n
  have φT:Tendsto φ atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n H
    dsimp [φ];omega
  let Q (n:ℕ):ExactThirdOrderData (m (φ n)) (z (φ n)) β (δ (φ n)) K (lam (φ n)):=
    (N0s (φ n) (by dsimp [φ];omega)).some
  exact exact_any_data_family (m∘φ) (z∘φ) (w∘φ) (δ∘φ) (lam∘φ) β K l Q bp β2
    (hw.comp φT) (φT.eventually HM) (L.comp φT) (hδ.comp φT) (hl.comp φT)

/-- Exact third-order lower coefficient on every second-order sharp family.
Any hypothetical smaller coefficient yields a convergent subsequence in
a bounded interval, then contradicts the preceding population theorem. -/
theorem actual_integrable_exact_family_lower {Ω:ℕ → Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n → ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0 ≤ X n w)
    (N:ℕ → ℕ)(v:∀ n,Fin (N n) → NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n → (v n i:ℝ) ≤ (v n (b n):ℝ))
    (z w:ℕ → ℝ)(β K c:ℝ)(bp:0<β)(β2:β^2=2/5)(Kp:0<K)(Kb:2*β/5<K)
    (hw:Tendsto w atTop atTop)(hwz:∀ᶠ n in atTop,w n^2=z n):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let A n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
    (∀ᶠ n in atTop,z n^2=((A n).card:ℝ) ∧ (A n).Nonempty ∧ 0<revealedOrder (G n)) → 
    Tendsto δ atTop (𝓝 (2*β/5)) → c<4/(5*Real.sqrt β) → 
    ∀ᶠ n in atTop,c ≤ w n*(δ n-2*β/5):=by
  dsimp only
  intro H hδ hc
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let G n:=oneRandomStages (F n) (v n) (x n)
  let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
  let J n:=w n*(δ n-2*β/5)
  have pos:∀ᶠ n in atTop,0 ≤ J n:=by
    filter_upwards [H,hwz,hw.eventually (eventually_ge_atTop (50000:ℝ))] with n H0 W0 Wn
    have zp:0<z n:=by rw [←W0];positivity
    have wp:0<w n:=by linarith
    have R:=actual_integrable_third_order_lower (P n) (X n) (hx n) (ix n) (px n) (v n) (x n) (b n) (bx n) (bounds n)
      (z n) (w n) β (δ n) zp H0.1 Wn W0 bp β2 le_rfl H0.2.1 H0.2.2
    dsimp [J];apply mul_nonneg wp.le
    linarith only [R,show 0<1/(1000*w n) by positivity]
  by_contra! h
  have freq:∃ᶠ n in atTop,J n∈Set.Icc (0:ℝ) c:=by
    have Hf:∃ᶠ n in atTop,J n<c:=by simpa only [not_eventually,not_le] using h
    exact (Hf.and_eventually pos).mono (fun n H=>⟨H.2,H.1.le⟩)
  obtain ⟨l,lI,φ,φm,φL⟩:=isCompact_Icc.tendsto_subseq' freq
  have φT:Tendsto φ atTop atTop:=φm.tendsto_atTop
  have res:=actual_exact_convergent (fun n=>P (φ n)) (fun n=>X (φ n))
    (fun n=>hx (φ n)) (fun n=>ix (φ n)) (fun n=>px (φ n))
    (N∘φ) (fun n=>v (φ n)) (fun n=>x (φ n)) (fun n=>b (φ n)) (fun n=>bx (φ n))
    (fun n=>bounds (φ n)) (z∘φ) (w∘φ) β K l bp β2 Kp Kb
    (hw.comp φT) (φT.eventually hwz) (φT.eventually H) (hδ.comp φT) φL
  linarith only [lI.2,res,hc]

theorem actual_integrable_exact_unconditional_lower {Ω:ℕ → Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n → ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0 ≤ X n w)
    (N:ℕ → ℕ)(v:∀ n,Fin (N n) → NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n → (v n i:ℝ) ≤ (v n (b n):ℝ))
    (z w:ℕ → ℝ)(β K c:ℝ)(bp:0<β)(β2:β^2=2/5)(Kp:0<K)(Kb:2*β/5<K)
    (hw:Tendsto w atTop atTop)(hwz:∀ᶠ n in atTop,w n^2=z n):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let A n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
    (∀ᶠ n in atTop,z n^2=((A n).card:ℝ) ∧ (A n).Nonempty ∧ 0<revealedOrder (G n)) → 
    c<4/(5*Real.sqrt β) → 
    ∀ᶠ n in atTop,c ≤ w n*(δ n-2*β/5):=by
  dsimp only
  intro H hc
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let G n:=oneRandomStages (F n) (v n) (x n)
  let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
  let J n:=w n*(δ n-2*β/5)
  have pos:∀ᶠ n in atTop,0 ≤ J n:=by
    filter_upwards [H,hwz,hw.eventually (eventually_ge_atTop (50000:ℝ))] with n H0 W0 Wn
    have zp:0<z n:=by rw [←W0];positivity
    have wp:0<w n:=by linarith
    have R:=actual_integrable_third_order_lower (P n) (X n) (hx n) (ix n) (px n) (v n) (x n) (b n) (bx n) (bounds n)
      (z n) (w n) β (δ n) zp H0.1 Wn W0 bp β2 le_rfl H0.2.1 H0.2.2
    dsimp [J];apply mul_nonneg wp.le
    linarith only [R,show 0<1/(1000*w n) by positivity]
  by_contra! h
  have freq:∃ᶠ n in atTop,J n∈Set.Icc (0:ℝ) c:=by
    have Hf:∃ᶠ n in atTop,J n<c:=by simpa only [not_eventually,not_le] using h
    exact (Hf.and_eventually pos).mono (fun n H=>⟨H.2,H.1.le⟩)
  obtain ⟨l,lI,φ,φm,φL⟩:=isCompact_Icc.tendsto_subseq' freq
  have φT:Tendsto φ atTop atTop:=φm.tendsto_atTop
  have W:Tendsto (fun n=>(w (φ n))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (hw.comp φT)
  have D:Tendsto (fun n=>δ (φ n)-2*β/5) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>J (φ n)*(w (φ n))⁻¹) atTop (𝓝 0) by simpa [Function.comp_def] using φL.mul W).congr'
    filter_upwards [(hw.comp φT).eventually (eventually_gt_atTop (0:ℝ))] with n Hn
    dsimp [J] at *
    field_simp [Hn.ne'] <;> ring
  have D0:Tendsto (δ∘φ) atTop (𝓝 (2*β/5)):=by
    convert D.add (tendsto_const_nhds (x:=2*β/5)) using 1 <;> simp [Function.comp_def]
  have res:=actual_exact_convergent (fun n=>P (φ n)) (fun n=>X (φ n))
    (fun n=>hx (φ n)) (fun n=>ix (φ n)) (fun n=>px (φ n))
    (N∘φ) (fun n=>v (φ n)) (fun n=>x (φ n)) (fun n=>b (φ n)) (fun n=>bx (φ n))
    (fun n=>bounds (φ n)) (z∘φ) (w∘φ) β K l bp β2 Kp Kb
    (hw.comp φT) (φT.eventually hwz) (φT.eventually H) D0 φL
  linarith only [lI.2,res,hc]

#print axioms actual_integrable_exact_unconditional_lower
#print axioms actual_exact_convergent
#print axioms actual_integrable_exact_family_lower
end
end HeterogeneousSure
end OrderValue
