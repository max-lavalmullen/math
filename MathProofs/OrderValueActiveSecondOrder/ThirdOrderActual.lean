import MathProofs.OrderValueActiveSecondOrder.ThirdOrderUniversalProfile
import MathProofs.OrderValueActiveSecondOrder.PriceRigidity
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_third_order_lower (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i))
    (Rpos:0<M.RB U)(z w b δ:ℝ)(hz:0<z)(hz2:z^2=(U.card:ℝ))(wlarge:50000≤w)(w2:w^2=z)
    (bp:0<b)(hb:b^2=2/5)(hδ:z*(2/5-(U.card:ℝ)*(1-M.HB U/M.RB U))≤δ):
    2*b/5+1/(1000*w)<δ:=by
  let x:=xAvg F B c U
  let g (r:ℕ):=subsetAvg U r (subsetG M)
  let v (r:ℕ):=subsetAvg U r (subsetV M)
  let a (j:ℕ):ℝ:=subsetAvg U (min (j+1) U.card) (fun T=>F (top c T)-B)
  obtain ⟨xn,yn,L,C⟩:=active_average_bounds hF muB bounds U Subset.rfl hne active
  have BS:5/2*x≤base F B:=by unfold base;dsimp [x];linarith only [L,C,yn]
  have ybE:yAvg F B c U≤2*(base F B-5/2*x)/3:=by unfold base;dsimp [x];linarith only [L,C]
  have D:=averaged_D_sum M hF muB bounds U.card le_rfl
  have E:=averaged_E_sum M muB U.card le_rfl
  rw [subsetAvg_full] at D E
  unfold subsetD at D
  unfold subsetE at E
  have GC:∀ r:ℕ,1≤r → r≤U.card → g r≤x:=by
    intro r rp rm
    exact averaged_G_le_x M hF muB active r (by omega) rm
  have GV:∀ r:ℕ,1≤r → r≤U.card → g r≤v r:=fun r _ _=>averaged_G_le_V M r
  have VN:∀ r:ℕ,r≤U.card → 0≤v r:=fun r _=>averaged_V_nonneg_rank M r
  have Rank:∀ r s:ℕ,1≤r → r≤s → s≤U.card → (s:ℝ)*v r≤(r:ℝ)*v s:=
    fun r s rp rs sm=>averaged_V_rank_ratio M hF muB active r s rp rs sm
  have monoSet:Monotone (fun T:Finset α=>F (top c T)-B):=by
    intro S T h
    exact sub_le_sub_right (hF.mono (top_mono c h)) B
  have rankMono:∀ r s:ℕ, r≤s → s≤U.card →
      subsetAvg U r (fun T=>F (top c T)-B)≤subsetAvg U s (fun T=>F (top c T)-B):=by
    intro r s rs
    induction s,rs using Nat.le_induction with
    | base=>intro _;rfl
    | succ s rs ih=>intro sm;exact (ih (by omega)).trans (subsetAvg_mono_rank U s sm _ monoSet)
  have amono:Monotone a:=by
    intro i j ij
    exact rankMono _ _ (min_le_min_right _ (by omega)) (min_le_right _ _)
  have ae (r:ℕ)(rm:r≤U.card):v r=∑ j∈range r,a j:=by
    dsimp [v]
    rw [averaged_V_sum M hF muB active r rm]
    apply sum_congr rfl
    intro j hj
    change subsetAvg U (j+1) _=subsetAvg U (min (j+1) U.card) _
    rw [min_eq_left (by have I:=mem_range.mp hj;omega)]
  have au:∀ j:ℕ,j<U.card → a j≤((j:ℝ)+1)*yAvg F B c U:=by
    intro j jm
    dsimp [a]
    rw [min_eq_left (by omega)]
    have I:=averaged_surplus_max_le_mean hF hne active (j+1) (by omega) (by omega)
    simpa only [Nat.cast_succ] using I
  exact universal_third_order_profile a g v x (yAvg F B c U) (M.RB U) (M.HB U) (base F B) z w b δ U.card (by exact card_pos.mpr hne)
    xn Rpos BS yn ybE hz hz2 wlarge w2 bp hb hδ GC GV VN Rank amono ae au D E

/-- Actual arbitrary integrable law and arbitrary inactive labels. -/
theorem actual_integrable_third_order_lower {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let S:=activeSet F B c U
    let m:ℝ:=S.card
    let G:=oneRandomStages F c x
    ∀ z w β δ:ℝ,0<z → z^2=m → 50000≤w → w^2=z → 0<β → β^2=2/5 →
      z*(2/5-m*(1-hiddenOrder G/revealedOrder G))≤δ →
      S.Nonempty → 0<revealedOrder G → 2*β/5+1/(1000*w)<δ:=by
  dsimp only
  intro z w β δ hz hz2 wlarge w2 bp hβ hδ hne Rpos
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let B:ℝ:=c b
  let S:=activeSet F B c U
  let G:=oneRandomStages F c x
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤B:=by intro i hi;exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let M:=actualRecurrences F shape c x b bx U xu bu ub
  have allU:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by ext i;simp [U];tauto
  have Rval:M.RB U=revealedOrder G:=by
    change revTest G id (insert b (insert x U))=revealedOrder G
    rw [allU];simp [revealedOrder,revTest]
  have Hval:M.HB U=hiddenOrder G:=by
    change hidSet G (insert b (insert x U))=hiddenOrder G
    rw [allU];simp [hiddenOrder,hidSet]
  have RP:0<M.RB U:=Rval ▸ Rpos
  change z*(2/5-(S.card:ℝ)*(1-hiddenOrder G/revealedOrder G))≤δ at hδ
  rw [←Rval,←Hval] at hδ
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M shape h ub U Subset.rfl
    rw [←E,div_self RP.ne',sub_self,mul_zero,sub_zero] at hδ
    by_contra! contra
    have H:=third_order_small_budget (S.card:ℝ) z w β δ wlarge w2 hz2 bp hβ contra
    linarith only [hδ,H.1,H.2.1,hz]
  · have Ss:S⊆U:=active_subset U
    have Re:=rb_eq_prune M shape U Subset.rfl
    have He:=hb_ge_prune M shape ub U Subset.rfl
    change M.RB U=M.RB S at Re
    change M.HB S≤M.HB U at He
    have RPS:0<M.RB S:=Re ▸ RP
    have AP:∀ i∈S,B≤F (c i):=fun i hi=>(active_mem U i).mp hi |>.2
    let Q:Recurrences F c B S := ⟨M.H,M.R,M.HB,M.RB,
      fun T hs=>M.h_rec T (hs.trans Ss),fun T hs=>M.r_rec T (hs.trans Ss),
      fun T hs=>M.hb_rec T (hs.trans Ss),fun T hs=>M.rb_rec T (hs.trans Ss)⟩
    have I:=div_le_div_of_nonneg_right He RPS.le
    have J:=mul_le_mul_of_nonneg_left (sub_le_sub_left I 1) (show 0≤(S.card:ℝ) from Nat.cast_nonneg _)
    have H:=mul_le_mul_of_nonneg_left (sub_le_sub_left J (2/5)) hz.le
    rw [Re] at hδ
    have δQ:z*(2/5-(S.card:ℝ)*(1-Q.HB S/Q.RB S))≤δ:=H.trans hδ
    exact active_third_order_lower Q shape h.le (fun i hi=>ub i (Ss hi)) hne AP RPS z w β δ hz hz2 wlarge w2 bp hβ δQ

#print axioms active_third_order_lower
#print axioms actual_integrable_third_order_lower
end
end HeterogeneousSure
end OrderValue
