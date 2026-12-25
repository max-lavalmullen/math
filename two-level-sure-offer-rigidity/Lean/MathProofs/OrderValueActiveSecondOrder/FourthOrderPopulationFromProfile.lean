import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerMesoscopic
import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualPopulationDataUniversal
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 0

/-- Population level counts and the normalized first moment are rigid
whenever the actual fourth-order rank profile is sharp. -/
theorem fourth_population_from_profile (N:ℕ→ℕ)(A:∀ n,Finset (Fin (N n)))
    (y:∀ n,Fin (N n)→NNReal)(Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(a2:α^2=b)
    (M:Tendsto (fun n=>(Q n).m) atTop atTop)
    (valid:∀ n,(Q n).valid)(meq:∀ n,(Q n).m=(A n).card)
    (cap:∀ n,(Q n).cap=top (y n) (A n))
    (Yeq:∀ n,(Q n).Y=average (fun i=>max 0 ((y n i:ℝ)-(Q n).baseline)) (A n))
    (inc:∀ n j,(Q n).inc j=subsetAvg (A n) (min (j+1) (A n).card) (top (y n)))
    (P:Tendsto (fun n=>(Q n).pbar) atTop (𝓝 (1/b)))
    (C:Tendsto (fun n=>(Q n).Mbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun n=>(Q n).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun n=>(Q n).Bbar) atTop (𝓝 0))
    (Ex:∀ j:ℕ→ℕ,∀ s:ℝ,Tendsto (fun n=>((j n+1:ℕ):ℝ)*(Q n).u) atTop (𝓝 s) →
      Tendsto (fun n=>(Q n).inc (j n)/(Q n).p) atTop (𝓝 (1-Real.exp (-α*s)))):
    Tendsto (fun n=>average (fun i=>(y n i:ℝ)) (A n)/(top (y n) (A n)*(Q n).u)) atTop (𝓝 α) ∧
    ∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>((A n).filter (fun i=>θ*top (y n) (A n)<(y n i:ℝ))).card/
        (((A n).card:ℝ)*(Q n).u)) atTop (𝓝 α):=by
  let m n:ℕ:=(Q n).m
  let u n:ℝ:=(Q n).u
  let r n:ℕ:=⌊fourthW (m n)⌋₊
  let K n:ℝ:=(Q n).cap
  have U:Tendsto u atTop (𝓝 0):=fourthU_limit.comp M
  have up:∀ n,0<u n:=by
    intro n
    unfold u FourthGlobalProfile.u fourthU
    have H:=fourthW_pos (Q n).m (valid n).1
    positivity
  have ne:∀ n,(A n).Nonempty:=by
    intro n;apply card_pos.mp;rw [←meq];exact (valid n).1
  have cp:∀ n,0<K n:=fun n=>(valid n).2.2.2.2.2.2.2.2.2.2.2.1
  have ppos:∀ n,0<(Q n).p:=fun n=>(valid n).2.2.2.2.2.2.2.2.1
  have CR:Tendsto (fun n=>(Q n).p/K n) atTop (𝓝 1):=by
    apply (show Tendsto (fun n=>(Q n).pbar/(Q n).Mbar) atTop (𝓝 1) by simpa [bp.ne'] using P.div C (one_div_ne_zero bp.ne')).congr
    intro n
    unfold FourthGlobalProfile.Mbar FourthGlobalProfile.pbar
    rw [div_div_div_comm,div_self (pow_ne_zero _ (up n).ne'),div_one]
  have YC:Tendsto (fun n=>(Q n).Y/(K n*u n)) atTop (𝓝 α):=by
    have E:(1/α)/(1/b)=α:=by field_simp [ap.ne',bp.ne'];nlinarith only [a2]
    rw [←E]
    apply (Y.div C (one_div_ne_zero bp.ne')).congr
    intro n
    unfold FourthGlobalProfile.Ybar FourthGlobalProfile.Mbar
    change (Q n).Y/u n^3/(K n/u n^2)=(Q n).Y/(K n*u n)
    field_simp [(cp n).ne',(up n).ne'] <;> ring
  have BC:Tendsto (fun n=>(Q n).baseline/(K n*u n)) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>(Q n).Bbar/(Q n).Mbar) atTop (𝓝 0) by simpa using B.div C (one_div_ne_zero bp.ne')).congr
    intro n
    unfold FourthGlobalProfile.Bbar FourthGlobalProfile.Mbar
    change (Q n).baseline/u n^3/(K n/u n^2)=(Q n).baseline/(K n*u n)
    field_simp [(cp n).ne',(up n).ne'] <;> ring
  constructor
  · have Up:Tendsto (fun n=>(Q n).Y/(K n*u n)+(Q n).baseline/(K n*u n)) atTop (𝓝 α):=by simpa using YC.add BC
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' YC Up
    · filter_upwards with n
      rw [←cap n,Yeq]
      apply div_le_div_of_nonneg_right _ (mul_nonneg (cp n).le (up n).le)
      unfold average
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i hi
      have bz:0≤(Q n).baseline:=(valid n).2.2.2.2.2.2.2.2.2.2.1
      exact max_le (by positivity) (by linarith)
    · filter_upwards with n
      rw [←cap n,←add_div,Yeq]
      apply div_le_div_of_nonneg_right _ (mul_nonneg (cp n).le (up n).le)
      have HS:(∑ i∈A n,(y n i:ℝ))≤∑ i∈A n,(max 0 ((y n i:ℝ)-(Q n).baseline)+(Q n).baseline):=by
        apply sum_le_sum
        intro i hi
        linarith only [le_max_right 0 ((y n i:ℝ)-(Q n).baseline)]
      rw [sum_add_distrib,sum_const,nsmul_eq_mul] at HS
      unfold average
      have mn:0<((A n).card:ℝ):=by exact_mod_cast card_pos.mpr (ne n)
      apply (div_le_iff₀ mn).mpr
      field_simp [mn.ne'] <;> nlinarith only [HS]
  · intro θ θp θ1
    have R:Tendsto (fun n=>(r n:ℝ)*u n) atTop (𝓝 1):=fourth_mesoscopic_floor m M
    have R2:Tendsto (fun n=>((2*r n:ℕ):ℝ)*u n) atTop (𝓝 2):=by
      apply (show Tendsto (fun n=>2*((r n:ℝ)*u n)) atTop (𝓝 2) by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul R).congr
      intro n
      push_cast
      ring
    obtain ⟨rm,err1⟩:=fourth_mesoscopic_error m r 1 M R
    obtain ⟨r2m,err2⟩:=fourth_mesoscopic_error m (fun n=>2*r n) 2 M R2
    have rp:∀ᶠ n in atTop,0<r n:=by
      filter_upwards [R.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with n H
      by_contra! h
      rw [show r n=0 by omega] at H
      norm_num at H
    have T1:Tendsto (fun n=>((r n-1+1:ℕ):ℝ)*u n) atTop (𝓝 1):=by
      apply R.congr'
      filter_upwards [rp] with n H
      rw [show r n-1+1=r n by omega]
    have T2:Tendsto (fun n=>((2*r n-1+1:ℕ):ℝ)*u n) atTop (𝓝 2):=by
      apply R2.congr'
      filter_upwards [rp] with n H
      rw [show 2*r n-1+1=2*r n by omega]
    have E1:=Ex (fun n=>r n-1) 1 T1
    have E2:=Ex (fun n=>2*r n-1) 2 T2
    have Rank1:Tendsto (fun n=>subsetAvg (A n) (r n) (top (y n))/top (y n) (A n)) atTop (𝓝 (1-Real.exp (-α))):=by
      apply (show Tendsto (fun n=>(Q n).inc (r n-1)/(Q n).p*((Q n).p/K n)) atTop (𝓝 (1-Real.exp (-α))) by simpa using E1.mul CR).congr'
      filter_upwards [rp,rm] with n H Hr
      rw [inc,show r n-1+1=r n by omega,min_eq_left (show r n≤(A n).card by rw [←meq];exact Hr.le),←cap n]
      dsimp [K]
      field_simp [(ppos n).ne',(cp n).ne'] <;> ring
    have Rank2:Tendsto (fun n=>subsetAvg (A n) (2*r n) (top (y n))/top (y n) (A n)) atTop (𝓝 (1-(Real.exp (-α))^2)):=by
      have Ex2:Real.exp (-α*2)=(Real.exp (-α))^2:=by rw [show -α*2=-α+-α by ring,Real.exp_add,pow_two]
      rw [←Ex2]
      apply (show Tendsto (fun n=>(Q n).inc (2*r n-1)/(Q n).p*((Q n).p/K n)) atTop (𝓝 (1-Real.exp (-α*2))) by simpa using E2.mul CR).congr'
      filter_upwards [rp,r2m] with n H Hr
      rw [inc,show 2*r n-1+1=2*r n by omega,min_eq_left (show 2*r n≤(A n).card by rw [←meq];exact Hr.le),←cap n]
      dsimp [K]
      field_simp [(ppos n).ne',(cp n).ne'] <;> ring
    apply population_threshold_from_ranks N A y u r α θ ap θp θ1 ne (fun n=>by rw [←cap];exact cp n) U (Eventually.of_forall up) R
      (by filter_upwards [rp,r2m] with n H H2;rw [←meq];exact ⟨H,H2⟩) ?_ ?_ Rank1 Rank2
    · apply err1.congr
      intro n;rw [←meq]
    · apply err2.congr
      intro n;rw [←meq]

#print axioms fourth_population_from_profile
end
end HeterogeneousSure
end OrderValue
