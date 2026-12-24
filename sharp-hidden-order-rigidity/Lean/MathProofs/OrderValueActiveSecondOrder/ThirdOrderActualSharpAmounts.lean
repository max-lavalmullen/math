import MathProofs.OrderValueActiveSecondOrder.ThirdOrderSureAmountRigidity
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
theorem actual_exact_sharp_amount_rigidity {Ω:ℕ  →  Type*}[∀ n,MeasurableSpace (Ω n)]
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
    let J n:=average (fun i=>max 0 ((v n i:ℝ)-F n 0)) (A n)
    (∀ᶠ n in atTop,0<d n) ∧
    Tendsto (fun n=>w n^3*(J n/d n)) atTop (𝓝 (1/Real.sqrt β)) ∧
    Tendsto (fun n=>w n^3*((F n 0-d n)/d n)) atTop (𝓝 (1/Real.sqrt β)) ∧
    Tendsto (fun n=>w n^3*((B n-2*d n)/d n)) atTop (𝓝 (2/Real.sqrt β)) ∧
    Tendsto (fun n=>w n^3*(stageDefect (F n) (B n)/d n)) atTop (𝓝 0) ∧
    (∀ ε:ℝ,0<ε → ε≤1 → Tendsto (fun n=>w n^3*(P n).real {ω|ε*d n≤X n ω}) atTop (𝓝 0)) ∧
    (∀ᶠ n in atTop,∀ i∈A n,d n+J n≤(v n i:ℝ)) ∧
    Tendsto (fun n=>w n^3*(average (fun i=>max 0 (F n 0-(v n i:ℝ))) (A n)/d n)) atTop (𝓝 0):=by
  dsimp only
  intro H hδ hl hsharp
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let d n:=xAvg (F n) (B n) (v n) (A n)
  let baseline n:=max 0 (F n (F n 0)-B n)
  let Y n:=average (fun i=>max 0 (surplus (F n) (B n) (v n i)-baseline n)) (A n)
  let J n:=average (fun i=>max 0 ((v n i:ℝ)-F n 0)) (A n)
  let e n:=base (F n) (B n)-5/2*d n
  let q n:=e n/d n
  let α:=Real.sqrt β
  have ap:0<α:=Real.sqrt_pos.2 bp
  obtain ⟨dp,YT,BT,MT,QT⟩:=actual_exact_sharp_price_rigidity P X hx ix px N v x b bx bounds z w β K l bp β2 Kp Kb hw hwz H hδ hl hsharp
  change Tendsto (fun n=>w n^3*q n) atTop (𝓝 (5/(2*α))) at QT
  change Tendsto (fun n=>w n^3*(Y n/d n)) atTop (𝓝 (1/α)) at YT
  change Tendsto (fun n=>w n^3*(stageDefect (F n) (d n)/d n)) atTop (𝓝 0) at MT
  have wp:∀ᶠ n in atTop,0<w n:=hw.eventually (eventually_gt_atTop 0)
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have qT:Tendsto q atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>w n^3*q n*(w n)⁻¹^3) atTop (𝓝 0) by simpa using QT.mul (W.pow 3)).congr'
    filter_upwards [wp] with n H
    field_simp
  have shape (n:ℕ):StageShape (F n):=integrable_stage_shape (P n) (X n) (hx n) (ix n) (px n)
  have bound (n:ℕ):∀ i∈A n,(v n i:ℝ)≤B n:=by
    intro i hi
    have hu: i∈U n:=active_subset (U n) hi
    exact bounds n i (mem_erase.mp (mem_erase.mp hu).2).1
  have act (n:ℕ):∀ i∈A n,B n≤F n (v n i):=fun i hi=>(active_mem (U n) i).mp hi |>.2
  have ids:∀ᶠ n in atTop,B n=d n+F n 0+J n ∧ e n=3/2*(F n 0-d n)+J n-stageDefect (F n) (B n)/2:=by
    filter_upwards [H] with n E
    exact active_untruncated_price_identity E.2.1
  have Jn (n:ℕ):0≤J n:=by
    unfold J average
    exact div_nonneg (sum_nonneg fun i hi=>le_max_left _ _) (Nat.cast_nonneg _)
  have large:∀ᶠ n in atTop, B n≤5/2*d n ∧ d n≤B n ∧ F n 0≤B n:=by
    filter_upwards [H,ids,dp,qT.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with n E I D Q
    have muB:F n 0≤B n:=by linarith only [I.1,Jn n,D]
    have R:=active_price_rigidity (shape n) muB (bound n) E.2.1 (act n)
    have L:e n≤d n/4:=(div_le_iff₀ D).mp Q.le |>.trans_eq (by ring)
    have RB:B n≤2*d n+2*e n:=R.2.2.2.2.2.1
    have BL:2*d n≤B n:=R.2.2.2.2.1
    change 0<d n at D
    exact ⟨by linarith only [RB,L],by linarith only [BL,D],muB⟩
  have JT:Tendsto (fun n=>w n^3*(J n/d n)) atTop (𝓝 (1/α)):=by
    have UT:Tendsto (fun n=>w n^3*q n-3/2*(w n^3*(Y n/d n))) atTop (𝓝 (1/α)):=by
      convert QT.sub ((tendsto_const_nhds (x:=(3/2:ℝ))).mul YT) using 1
      ring
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' YT UT
    · filter_upwards [H,dp,wp] with n E D W
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (untruncated_surplus_ge_high (shape n) E.2.1 (integralStage_lipschitz (P n) (X n) (ix n))) D.le) (pow_nonneg W.le 3)
    · filter_upwards [H,dp,wp,large] with n E D W L
      have R:=joint_untruncated_surplus_budget (shape n) L.2.2 (bound n) E.2.1 (act n) (integralStage_lipschitz (P n) (X n) (ix n)) D L.1
      have mn:0≤stageDefect (F n) (d n):=by unfold stageDefect;linarith only [(shape n).upper (d n) D.le]
      have bn:0≤baseline n:=le_max_left _ _
      change 3/2*Y n+J n+3/2*baseline n+stageDefect (F n) (d n)/4≤e n at R
      have U:J n≤e n-3/2*Y n:=by linarith only [R,mn,bn]
      have Q:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right U D.le) (pow_nonneg W.le 3)
      dsimp [q]
      convert Q using 1 <;> ring
  have MBT:Tendsto (fun n=>w n^3*(stageDefect (F n) (B n)/d n)) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (tendsto_const_nhds (x:=(3:ℝ))).mul MT)
    · filter_upwards [dp,wp,large] with n D W L
      have N:0≤stageDefect (F n) (B n):=by unfold stageDefect;linarith only [(shape n).upper (B n) (D.le.trans L.2.1)]
      exact mul_nonneg (pow_nonneg W.le 3) (div_nonneg N D.le)
    · filter_upwards [dp,wp,large] with n D W L
      have I:=stageDefect_scale (shape n) (d n) (B n) (d n) D le_rfl L.2.1 (by linarith only [L.1,D])
      have Q:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right I D.le) (pow_nonneg W.le 3)
      convert Q using 1 <;> ring
  have muT:Tendsto (fun n=>w n^3*((F n 0-d n)/d n)) atTop (𝓝 (1/α)):=by
    have T:=((tendsto_const_nhds (x:=(2/3:ℝ))).mul ((QT.sub JT).add ((tendsto_const_nhds (x:=(1/2:ℝ))).mul MBT)))
    have eq: (2/3:ℝ)*(5/(2*α)-1/α+1/2*0)=1/α:=by ring
    rw [eq] at T
    apply T.congr'
    filter_upwards [ids,dp] with n I D
    dsimp [q]
    rw [I.2]
    ring
  have BT2:Tendsto (fun n=>w n^3*((B n-2*d n)/d n)) atTop (𝓝 (2/α)):=by
    have T:=muT.add JT
    rw [show 1/α+1/α=2/α by ring] at T
    apply T.congr'
    filter_upwards [ids,dp] with n I D
    rw [I.1]
    ring
  have lo:∀ᶠ n in atTop,∀ i∈A n,d n+J n≤(v n i:ℝ):=by
    filter_upwards [H] with n E
    exact active_sure_lower_from_untruncated (shape n) E.2.1 (act n)
  have negT:Tendsto (fun n=>w n^3*(average (fun i=>max 0 (F n 0-(v n i:ℝ))) (A n)/d n)) atTop (𝓝 0):=by
    have T:=muT.sub JT
    rw [sub_self] at T
    have V:Tendsto (fun n=>max 0 (w n^3*((F n 0-d n)/d n)-w n^3*(J n/d n))) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=(0:ℝ))).max T
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds V
    · filter_upwards [dp,wp] with n D W
      exact mul_nonneg (pow_nonneg W.le 3) (div_nonneg (by unfold average;exact div_nonneg (sum_nonneg fun i hi=>le_max_left _ _) (Nat.cast_nonneg _)) D.le)
    · filter_upwards [H,lo,dp,wp] with n E L D W
      have Amean:average (fun i=>max 0 (F n 0-(v n i:ℝ))) (A n)≤max 0 (F n 0-d n-J n):=by
        apply average_le _ _ E.2.1
        intro i hi
        exact max_le_max le_rfl (by linarith only [L i hi])
      have Q:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Amean D.le) (pow_nonneg W.le 3)
      have I:w n^3*(max 0 (F n 0-d n-J n)/d n)=max 0 (w n^3*((F n 0-d n)/d n)-w n^3*(J n/d n)):=by
        rcases le_total (F n 0-d n-J n) 0 with A|A
        · rw [max_eq_left A,max_eq_left]
          · ring
          · have L:=mul_nonpos_of_nonneg_of_nonpos (pow_nonneg W.le 3) (div_nonpos_of_nonpos_of_nonneg A D.le)
            convert L using 1 <;> ring
        · rw [max_eq_right A,max_eq_right]
          · ring
          · have L:=mul_nonneg (pow_nonneg W.le 3) (div_nonneg A D.le)
            convert L using 1 <;> ring
      rw [I] at Q
      exact Q
  exact ⟨dp,JT,muT,BT2,MBT,fun ε ep e1=>rare_spike_probability_limit P X hx ix px w d (wp.mono fun _ H=>H.le) dp MT ε ep e1,lo,negT⟩

#print axioms actual_exact_sharp_amount_rigidity
end
end HeterogeneousSure
end OrderValue
