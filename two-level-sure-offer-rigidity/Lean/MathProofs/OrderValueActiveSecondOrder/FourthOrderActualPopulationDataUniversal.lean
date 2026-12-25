import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualPopulationDataFamily
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0
theorem actual_fourth_sharp_rank_population_data {Ω:ℕ  →  Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n  →  ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0  ≤  X n w)
    (N:ℕ  →  ℕ)(v:∀ n,Fin (N n)  →  NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n  →  (v n i:ℝ)  ≤  (v n (b n):ℝ))
    (β:ℝ)(bp:0<β)(β2:β^2=2/5):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let A n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let m n:ℕ:=(A n).card
    let u n:=fourthU (m n)
    let price n:ℝ:=(m n:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n))
    Tendsto m atTop atTop →
    (∀ᶠ n in atTop,0<revealedOrder (G n)) →
    Tendsto (fun n=>(2/5-price n-(2*β/5)*(u n)^2-(4/(5*Real.sqrt β))*(u n)^3)/(u n)^4) atTop (𝓝 (-12/25)) →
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
        Tendsto (fun n=>(Q4 n).inc (j n)/(Q4 n).p) atTop (𝓝 (1-Real.exp (-Real.sqrt β*s)))) :=by
  dsimp only
  intro M R sharp
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let m n:ℕ:=(A n).card
  let G n:=oneRandomStages (F n) (v n) (x n)
  let w n:=fourthW (m n)
  let z n:=w n^2
  let price n:ℝ:=(m n:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n))
  let δ n:=z n*(2/5-price n)
  let l:=4/(5*Real.sqrt β)
  have hw:Tendsto w atTop atTop:=fourthW_grows.comp M
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have wp:∀ᶠ n in atTop,0<w n:=hw.eventually (eventually_gt_atTop 0)
  have H:∀ᶠ n in atTop,z n^2=(m n:ℝ) ∧ (A n).Nonempty ∧ 0<revealedOrder (G n):=by
    filter_upwards [M.eventually_gt_atTop 0,R] with n hn hr
    refine ⟨?_,Finset.card_pos.mp hn,hr⟩
    dsimp [z,w]
    rw [show (fourthW (m n)^2)^2=fourthW (m n)^4 by ring,fourthW_pow]
  have C:Tendsto (fun n=>w n*(w n*(δ n-2*β/5)-l)) atTop (𝓝 (-12/25)):=by
    apply sharp.congr'
    filter_upwards [wp] with n W0
    change (2/5-price n-(2*β/5)*(w n)⁻¹^2-l*(w n)⁻¹^3)/(w n)⁻¹^4=w n*(w n*(δ n-2*β/5)-l)
    dsimp [δ,z];field_simp [W0.ne'];ring
  have J:Tendsto (fun n=>w n*(δ n-2*β/5)) atTop (𝓝 l):=by
    have H0:= (C.mul W).add (tendsto_const_nhds (x:=l))
    apply (show Tendsto (fun n=>w n*(w n*(δ n-2*β/5)-l)*(w n)⁻¹+l) atTop (𝓝 l) by simpa only [mul_zero,zero_add] using H0).congr'
    filter_upwards [wp] with n Hn
    field_simp [Hn.ne'];ring
  have D:Tendsto δ atTop (𝓝 (2*β/5)):=by
    have H0:= (J.mul W).add (tendsto_const_nhds (x:=2*β/5))
    apply (show Tendsto (fun n=>w n*(δ n-2*β/5)*(w n)⁻¹+2*β/5) atTop (𝓝 (2*β/5)) by simpa only [mul_zero,zero_add] using H0).congr'
    filter_upwards [wp] with n Hn
    field_simp [Hn.ne'];ring
  exact actual_exact_fourth_family_rank_population_data P X hx ix px N v x b bx bounds z w β (1+2*β/5) l bp β2 (by positivity) (by linarith) hw (Eventually.of_forall fun _=>rfl) H D J rfl C

#print axioms actual_fourth_sharp_rank_population_data
end
end HeterogeneousSure
end OrderValue
