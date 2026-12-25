import MathProofs.OrderValueActiveSecondOrder.ThirdOrderActualSharpAmounts
import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualPopulationDataUniversal
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

theorem actual_fourth_sharp_sure_level_location {Ω:ℕ  →  Type*}[∀ n,MeasurableSpace (Ω n)]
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
    Tendsto (fun n=>(F n 0/d n-1)/(u n)^3) atTop (𝓝 (1/Real.sqrt β)) ∧
    Tendsto (fun n=>(B n/d n-2)/(u n)^3) atTop (𝓝 (2/Real.sqrt β)) ∧
    Tendsto (fun n=>((B n-F n 0)/d n-1)/(u n)^3) atTop (𝓝 (1/Real.sqrt β)) :=by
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
  let d n:=xAvg (F n) (B n) (v n) (A n)
  obtain ⟨dp,_,Mu,B0,_,_,_,_⟩:=actual_exact_sharp_amount_rigidity P X hx ix px N v x b bx bounds z w β (1+2*β/5) l bp β2 (by positivity) (by linarith) hw (Eventually.of_forall fun _=>rfl) H D J rfl
  have MT:Tendsto (fun n=>(F n 0/d n-1)/(fourthU (m n))^3) atTop (𝓝 (1/Real.sqrt β)):=by
    apply Mu.congr'
    filter_upwards [dp,wp] with n D W
    unfold fourthU
    change w n^3*((F n 0-d n)/d n)=(F n 0/d n-1)/(w n)⁻¹^3
    field_simp [D.ne',W.ne'] <;> ring
  have BT:Tendsto (fun n=>(B n/d n-2)/(fourthU (m n))^3) atTop (𝓝 (2/Real.sqrt β)):=by
    apply B0.congr'
    filter_upwards [dp,wp] with n D W
    unfold fourthU
    change w n^3*((B n-2*d n)/d n)=(B n/d n-2)/(w n)⁻¹^3
    field_simp [D.ne',W.ne'] <;> ring
  refine ⟨MT,BT,?_⟩
  have E:2/Real.sqrt β-1/Real.sqrt β=1/Real.sqrt β:=by ring
  rw [←E]
  apply (BT.sub MT).congr
  intro n
  ring

#print axioms actual_fourth_sharp_sure_level_location
end
end HeterogeneousSure
end OrderValue
