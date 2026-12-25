import MathProofs.OrderValueActiveSecondOrder.FourthOrderPopulationFromProfile
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- The actual active stage-surplus population of an arbitrary integrable
one-random-offer sharp panel has a binary mesoscopic level structure:
every fixed interior high-label count has the same limit, as does the
normalized total mass. -/
theorem actual_fourth_sharp_population_rigidity {Ω:ℕ→Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n→ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0≤X n w)
    (N:ℕ→ℕ)(v:∀ n,Fin (N n)→NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n → (v n i:ℝ)≤(v n (b n):ℝ))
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
    let s (n:ℕ)(i:Fin (N n)):=F n (v n i)-B n
    let M n:=F n (top (v n) (A n))-B n
    (∀ᶠ n in atTop,0<M n) ∧
    Tendsto (fun n=>average (s n) (A n)/(M n*u n)) atTop (𝓝 (Real.sqrt β)) ∧
    (∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>((A n).filter (fun i=>θ*M n<s n i)).card/((m n:ℝ)*u n)) atTop (𝓝 (Real.sqrt β))):=by
  dsimp only
  intro Mlim R sharp
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let m n:ℕ:=(A n).card
  let u n:=fourthU (m n)
  let d n:=xAvg (F n) (B n) (v n) (A n)
  let base0 n:=max 0 (F n (F n 0)-B n)
  let α:=Real.sqrt β
  have ap:0<α:=Real.sqrt_pos.2 bp
  have a2:α^2=β:=Real.sq_sqrt bp.le
  let s (n:ℕ)(i:Fin (N n)):=F n (v n i)-B n
  let M n:=F n (top (v n) (A n))-B n
  obtain ⟨k,Q,spec,Pv,Cv,Yv,Bv,_,_,_,_,_,Ex⟩:=
    actual_fourth_sharp_rank_population_data P X hx ix px N v x b bx bounds β bp β2 Mlim R sharp
  let φ n:=k+n
  let N' n:=N (φ n)
  let A' (n:ℕ):Finset (Fin (N' n)):=A (φ n)
  let y (n:ℕ)(i:Fin (N' n)):NNReal:=Real.toNNReal (s (φ n) i/d (φ n))
  have φT:Tendsto φ atTop atTop:=by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop j] with n H
    dsimp [φ];omega
  have Qvalid:∀ n,(Q n).valid:=fun n=>(spec n).1
  have Qm:∀ n,(Q n).m=(A' n).card:=fun n=>(spec n).2.1
  have dp:∀ n,0<d (φ n):=fun n=>(spec n).2.2.1
  have active:∀ n (i:Fin (N n)),i∈A n → B n≤F n (v n i):=by
    intro n i hi
    exact ((active_mem (U n) i).mp hi).2
  have shape:∀ n,StageShape (F n):=fun n=>integrable_stage_shape (P n) (X n) (hx n) (ix n) (px n)
  have mQ:Tendsto (fun n=>(Q n).m) atTop atTop:=(Mlim.comp φT).congr (fun n=>(Qm n).symm)
  have ne:∀ n,(A' n).Nonempty:=fun n=>card_pos.mp (by rw [←Qm];exact (Qvalid n).1)
  have yC:∀ n (i:Fin (N' n)),i∈A' n → (y n i:ℝ)=s (φ n) i/d (φ n):=by
    intro n i hi
    exact Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr (active (φ n) i hi)) (dp n).le)
  have capC:∀ n,top (y n) (A' n)=M (φ n)/d (φ n):=by
    intro n
    exact normalized_top_surplus (shape (φ n)) (dp n) (active (φ n)) _ Subset.rfl (ne n)
  have capQ:∀ n,(Q n).cap=top (y n) (A' n):=by
    intro n
    have H:=(spec n).2.2.2.2.2.2.1
    change (Q n).cap=subsetAvg (A' n) (A' n).card (fun T=>F (φ n) (top (v (φ n)) T)-B (φ n))/d (φ n) at H
    rw [H,subsetAvg_full,capC]
  have incQ:∀ n j,(Q n).inc j=subsetAvg (A' n) (min (j+1) (A' n).card) (top (y n)):=by
    intro n j
    have H:=(spec n).2.2.2.2.2.2.2.2.1 j
    change (Q n).inc j=subsetAvg (A' n) (min (j+1) (A' n).card) (fun T=>F (φ n) (top (v (φ n)) T)-B (φ n))/d (φ n) at H
    rw [H]
    symm
    exact normalized_rank_surplus (shape (φ n)) (dp n) (active (φ n)) _ (lt_min (by omega) (card_pos.mpr (ne n))) (min_le_right _ _)
  have YE:∀ n,(Q n).Y=average (fun i=>max 0 ((y n i:ℝ)-(Q n).baseline)) (A' n):=by
    intro n
    have YE:=(spec n).2.2.2.2.1
    have BE:=(spec n).2.2.2.2.2.1
    change (Q n).Y=average (fun i=>max 0 (s (φ n) i-base0 (φ n))) (A' n)/d (φ n) at YE
    change (Q n).baseline=base0 (φ n)/d (φ n) at BE
    rw [YE,BE]
    unfold average
    rw [show (∑ i∈A' n,max 0 ((y n i:ℝ)-base0 (φ n)/d (φ n)))=
        (∑ i∈A' n,max 0 (s (φ n) i-base0 (φ n)))/d (φ n) by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      rw [yC n i hi,←sub_div]
      rcases le_total 0 (s (φ n) i-base0 (φ n)) with H|H
      · rw [max_eq_right H,max_eq_right (div_nonneg H (dp n).le)]
      · rw [max_eq_left H,max_eq_left (div_nonpos_of_nonpos_of_nonneg H (dp n).le),zero_div]]
    ring
  obtain ⟨Mean,Levels⟩:=fourth_population_from_profile N' A' y Q β α bp ap a2 mQ Qvalid Qm capQ YE incQ Pv Cv Yv Bv Ex
  have Mp:∀ n,0<M (φ n):=by
    intro n
    have C:0<(Q n).cap:=(Qvalid n).2.2.2.2.2.2.2.2.2.2.2.1
    rw [capQ,capC] at C
    exact (div_pos_iff.mp C).resolve_right (by intro h;linarith only [h.2,dp n]) |>.1
  have uQ:∀ n,(Q n).u=u (φ n):=by intro n;unfold FourthGlobalProfile.u u m;rw [Qm]
  have RawMean:Tendsto (fun n=>average (s (φ n)) (A (φ n))/(M (φ n)*u (φ n))) atTop (𝓝 α):=by
    apply Mean.congr
    intro n
    rw [capC,uQ]
    have Av:average (fun i=>(y n i:ℝ)) (A' n)=average (s (φ n)) (A' n)/d (φ n):=by
      unfold average
      rw [show (∑ i∈A' n,(y n i:ℝ))=(∑ i∈A' n,s (φ n) i)/d (φ n) by rw [sum_div];exact sum_congr rfl (yC n)]
      ring
    rw [Av]
    have up:0<u (φ n):=by unfold u fourthU;have :=fourthW_pos (m (φ n)) (card_pos.mpr (ne n));positivity
    field_simp [(dp n).ne',(Mp n).ne',up.ne'] <;> ring
  have unshift (f:ℕ→ℝ) (a:ℝ) (H:Tendsto (fun n=>f (φ n)) atTop (𝓝 a)):Tendsto f atTop (𝓝 a):=by
    apply (tendsto_add_atTop_iff_nat k).1
    simpa only [φ,Nat.add_comm k] using H
  refine ⟨?_,unshift _ _ RawMean,?_⟩
  · apply eventually_atTop.2
    refine ⟨k,?_⟩
    intro n hn
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hn
    exact Mp l
  · intro θ θp θ1
    apply unshift
    apply (Levels θ θp θ1).congr
    intro n
    have sets:(A' n).filter (fun i=>θ*top (y n) (A' n)<(y n i:ℝ))=
        (A (φ n)).filter (fun i=>θ*M (φ n)<s (φ n) i):=by
      ext i
      simp only [mem_filter]
      refine and_congr_right (fun hi=>?_ )
      rw [capC,yC n i hi,←mul_div_assoc,div_lt_div_iff_of_pos_right (dp n)]
    rw [sets,uQ]

#print axioms actual_fourth_sharp_population_rigidity
end
end HeterogeneousSure
end OrderValue
