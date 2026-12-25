import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualSlacksFamily
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRareSpikes
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0
theorem actual_fourth_sharp_slacks {Ω:ℕ  →  Type*}[∀ n,MeasurableSpace (Ω n)]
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
    Tendsto (fun n=>((A n).card:ℝ)*(base (F n) (B n)/d n-5/2-5/2*Y n/d n)) atTop (𝓝 0) ∧
    Tendsto (fun n=>((A n).card:ℝ)*baseline n/d n) atTop (𝓝 0) ∧
    Tendsto (fun n=>((A n).card:ℝ)*stageDefect (F n) (d n)/d n) atTop (𝓝 0) ∧
    Tendsto (fun n=>((A n).card:ℝ)^2*(hiddenOrder (G n)-hidSet (G n) (insert (b n) (insert (x n) (A n))))/d n) atTop (𝓝 0) ∧
    Tendsto (fun n=>((A n).card:ℝ)^2*(hiddenOrder (G n)-hidSet (G n) (insert (b n) (insert (x n) (A n))))/revealedOrder (G n)) atTop (𝓝 0) ∧
    (∀ ε:ℝ,0<ε → ε≤1 → Tendsto (fun n=>((A n).card:ℝ)*(P n).real {ω|ε*d n≤X n ω}) atTop (𝓝 0)) ∧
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
      Tendsto (fun n=>(Q4 n).priceSlack) atTop (𝓝 0) :=by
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
  obtain ⟨B0,B1,S,I,tail⟩:=actual_exact_fourth_family_slacks P X hx ix px N v x b bx bounds z w β (1+2*β/5) l bp β2 (by positivity) (by linarith) hw (Eventually.of_forall fun _=>rfl) H D J rfl C
  have dp:∀ᶠ n in atTop,0<xAvg (F n) (B n) (v n) (A n):=by
    obtain ⟨k,Q,Qspec,_⟩:=tail
    apply eventually_atTop.mpr
    refine ⟨k,?_⟩
    intro n nk
    have I:= (Qspec (n-k)).2.2.1
    rwa [show k+(n-k)=n by omega] at I
  have prob:∀ ε:ℝ,0<ε → ε≤1 → Tendsto (fun n=>(m n:ℝ)*(P n).real {ω|ε*xAvg (F n) (B n) (v n) (A n)≤X n ω}) atTop (𝓝 0):=by
    intro ε ep e1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using S.div_const ε)
    · exact Eventually.of_forall fun n=>mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    · filter_upwards [dp] with n D
      have L:=mul_le_mul_of_nonneg_left (stageDefect_probability_bound (P n) (X n) (hx n) (ix n) (px n) (xAvg (F n) (B n) (v n) (A n)) ε D ep e1) (show 0≤(m n:ℝ) from Nat.cast_nonneg _)
      convert L using 1 <;> ring
  have dR:∀ᶠ n in atTop,xAvg (F n) (B n) (v n) (A n)≤revealedOrder (G n):=by
    filter_upwards [H] with n Hn
    have dB:xAvg (F n) (B n) (v n) (A n)≤B n:=by
      unfold xAvg
      apply average_le _ _ Hn.2.1 _
      intro i hi
      unfold deficit
      have Z:0≤max (v n i:ℝ) (F n 0):=(NNReal.coe_nonneg _).trans (le_max_left _ _)
      linarith
    have shape:=integrable_stage_shape (P n) (X n) (hx n) (ix n) (px n)
    have BR:B n≤revealedOrder (G n):=by
      unfold revealedOrder
      apply (le_div_iff₀ (show 0<((N n).factorial:ℝ) by positivity)).mpr
      have E:=list_sum_map_le ((Finset.univ:Finset (Fin (N n))).toList.permutations) (fun _=>B n) (revealedStage (G n)) (fun L hL=>by
        have Hm:b n∈L:=(List.mem_permutations.mp hL).mem_iff.mpr (by simp)
        exact revealed_ge_sure (F n) shape (v n) (x n) (b n) (bx n) L Hm)
      simpa [List.length_permutations,Finset.length_toList,mul_comm] using E
    exact dB.trans BR
  let diff n:= (m n:ℝ)^2*(hiddenOrder (G n)-hidSet (G n) (insert (b n) (insert (x n) (A n))))
  let d n:=xAvg (F n) (B n) (v n) (A n)
  have IR:Tendsto (fun n=>diff n/revealedOrder (G n)) atTop (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have A0:= (tendsto_zero_iff_abs_tendsto_zero (fun n=>diff n/d n)).1 I
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ A0
    filter_upwards [dp,R,dR] with n dP RP dH
    change |diff n/revealedOrder (G n)|≤|diff n/d n|
    have E:diff n/revealedOrder (G n)=(diff n/d n)*(d n/revealedOrder (G n)):=by
      have dp0:0<d n:=dP
      field_simp [dp0.ne',RP.ne']
    rw [E,abs_mul,abs_of_nonneg (div_nonneg dP.le RP.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one RP).mpr dH)
  exact ⟨B0,B1,S,I,IR,prob,tail⟩

#print axioms actual_fourth_sharp_slacks
end
end HeterogeneousSure
end OrderValue
