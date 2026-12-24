import MathProofs.OrderValueActiveSecondOrder.RankProfile
import MathProofs.OrderValueActiveSecondOrder.FiniteProfile
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- Finite uniform second-order upper bound on the loss for the actual
recurrences with m positive active labels. -/
theorem active_second_order_profile (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i))
    (Rpos:0<M.RB U)(z a b:ℝ)(hz:0≤z)(hz2:z^2=(U.card:ℝ))(ha:1≤a)(hb:0≤b)(hb2:b^2≤2/5):
    let m:ℝ:=U.card
    let N:ℝ:=(m+1)*(m+2)
    min (1/5) (min (m^2/(15*a*N)) (b*m*z/(N*(5/2+1/(2*a)))))≤
      2/5-m*(1-M.HB U/M.RB U):=by
  dsimp only
  let x:=xAvg F B c U
  let g (r:ℕ):=subsetAvg U r (subsetG M)
  let v (r:ℕ):=subsetAvg U r (subsetV M)
  obtain ⟨xn,yn,L,K⟩:=active_average_bounds hF muB bounds U Subset.rfl hne active
  have BS:5/2*x≤base F B:=by unfold base;dsimp [x];linarith only [L,K,yn]
  have D:=averaged_D_sum M hF muB bounds U.card le_rfl
  have E:=averaged_E_sum M muB U.card le_rfl
  rw [subsetAvg_full] at D E
  unfold subsetD at D
  unfold subsetE at E
  have GC:∀ r:ℕ,1≤r → r≤U.card → g r≤x:=by
    intro r rp rm
    exact averaged_G_le_x M hF muB active r (by omega) rm
  have GV:∀ r:ℕ,1≤r → r≤U.card → g r≤v r:=fun r _ _=>averaged_G_le_V M r
  have VN:∀ r:ℕ,1≤r → r≤U.card → 0≤v r:=fun r _ _=>averaged_V_nonneg_rank M r
  have Rank:∀ r s:ℕ,1≤r → r≤s → s≤U.card → (s:ℝ)*v r≤(r:ℝ)*v s:=
    fun r s rp rs sm=>averaged_V_rank_ratio M hF muB active r s rp rs sm
  exact profile_second_order g v x (M.RB U) (M.HB U) (base F B) z a b U.card (by exact card_pos.mpr hne)
    xn Rpos BS hz hz2 ha hb hb2 GC GV VN Rank D E

/-- The order-information deficit bound survives pruning inactive labels. -/
theorem pruned_second_order_profile (M:Recurrences F c B U)(hF:StageShape F)(B0:0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(Rpos:0<M.RB U)(z a b:ℝ)(hz:0≤z)
    (hz2:z^2=((activeSet F B c U).card:ℝ))(hne:(activeSet F B c U).Nonempty)
    (ha:1≤a)(hb:0≤b)(hb2:b^2≤2/5):
    let m:ℝ:=(activeSet F B c U).card
    let N:ℝ:=(m+1)*(m+2)
    min (1/5) (min (m^2/(15*a*N)) (b*m*z/(N*(5/2+1/(2*a)))))≤
      2/5-m*(1-M.HB U/M.RB U):=by
  dsimp only
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds U Subset.rfl
    rw [←E,div_self Rpos.ne',sub_self,mul_zero,sub_zero]
    exact (min_le_left _ _).trans (by norm_num)
  · let P:=activeSet F B c U
    have Ps:P⊆U:=active_subset U
    have R:=rb_eq_prune M hF U Subset.rfl
    have H:=hb_ge_prune M hF bounds U Subset.rfl
    change M.RB U=M.RB P at R
    change M.HB P≤M.HB U at H
    have RP:0<M.RB P:=R ▸ Rpos
    have AP:∀ i∈P,B≤F (c i):=fun i hi=>(active_mem U i).mp hi |>.2
    -- the recurrences restricted to P retain their exact subset values
    let Q:Recurrences F c B P := ⟨M.H,M.R,M.HB,M.RB,
      fun S hs=>M.h_rec S (hs.trans Ps), fun S hs=>M.r_rec S (hs.trans Ps),
      fun S hs=>M.hb_rec S (hs.trans Ps), fun S hs=>M.rb_rec S (hs.trans Ps)⟩
    have A:=active_second_order_profile Q hF h.le (fun i hi=>bounds i (Ps hi)) hne AP RP z a b hz hz2 ha hb hb2
    dsimp [Q] at A
    apply A.trans
    rw [R]
    have I:=div_le_div_of_nonneg_right H RP.le
    have J:=mul_le_mul_of_nonneg_left (sub_le_sub_left I 1) (show 0≤(P.card:ℝ) from Nat.cast_nonneg _)
    exact sub_le_sub_left J _

/-- The bound for independent actual stopping panels with one arbitrary
nonnegative integrable law and deterministic sure offers. -/
theorem actual_integrable_second_order {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let m:ℝ:=(activeSet F B c U).card
    let G:=oneRandomStages F c x
    ∀ z a d:ℝ, 0≤z → z^2=m → 1≤a → 0≤d → d^2≤2/5 →
      (activeSet F B c U).Nonempty → 0<revealedOrder G →
      let N:ℝ:=(m+1)*(m+2)
      min (1/5) (min (m^2/(15*a*N)) (d*m*z/(N*(5/2+1/(2*a)))))≤
        2/5-m*(1-hiddenOrder G/revealedOrder G):=by
  dsimp only
  intro z a d hz hz2 ha hd hd2 hne Rpos
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let m:ℝ:=(activeSet F (c b:ℝ) c U).card
  let G:=oneRandomStages F c x
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by intro i hi;exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let Q:=actualRecurrences F shape c x b bx U xu bu ub
  have allU:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by ext i;simp [U];tauto
  have Rval:Q.RB U=revealedOrder G:=by
    change revTest G id (insert b (insert x U))=revealedOrder G
    rw [allU];simp [revealedOrder,revTest]
  have Hval:Q.HB U=hiddenOrder G:=by
    change hidSet G (insert b (insert x U))=hiddenOrder G
    rw [allU];simp [hiddenOrder,hidSet]
  have RP:0<Q.RB U:=Rval ▸ Rpos
  have J:=pruned_second_order_profile Q shape (NNReal.coe_nonneg _) ub RP z a d hz hz2 hne ha hd hd2
  rw [Rval,Hval] at J
  exact J

#print axioms actual_integrable_second_order

#print axioms active_second_order_profile
#print axioms pruned_second_order_profile
end
end HeterogeneousSure
end OrderValue
