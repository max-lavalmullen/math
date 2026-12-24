import MathProofs.OrderValueActiveSecondOrder.ActualUpper
import MathProofs.OrderValueActiveSecondOrder.ProfileRigidity
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

def CrossingConclusion (g:ℕ→ℝ)(x z b δ K:ℝ)(m:ℕ):Prop:=
    0<x ∧ ∃ t:ℕ, 1≤t ∧ t≤m ∧ x≤g t ∧ (∀ r:ℕ,1≤r → r<t → g r<x) ∧
      0<δ ∧ 1/(90*K)≤(t:ℝ)/z ∧ (t:ℝ)/z≤36*K ∧
      ((t:ℝ)/z-b)^2≤72*K*(δ*((5/2)*(((m:ℝ)+1)*((m:ℝ)+2))/(m:ℝ)^2+90*K/z)-b)

theorem active_crossing_rigidity (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i))
    (Rpos:0<M.RB U)(z b δ K:ℝ)(hz:0<z)(hz2:z^2=(U.card:ℝ))(hb:b^2=2/5)
    (hK:0<K)(hδK:δ≤K)(large:K<z/5)(hδ:z*(2/5-(U.card:ℝ)*(1-M.HB U/M.RB U))≤δ):
    CrossingConclusion (fun r=>subsetAvg U r (subsetV M)) (xAvg F B c U) z b δ K U.card:=by
  let x:=xAvg F B c U
  let g (r:ℕ):=subsetAvg U r (subsetG M)
  let v (r:ℕ):=subsetAvg U r (subsetV M)
  obtain ⟨xn,yn,L,C⟩:=active_average_bounds hF muB bounds U Subset.rfl hne active
  have BS:5/2*x≤base F B:=by unfold base;dsimp [x];linarith only [L,C,yn]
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
  exact profile_crossing_rigidity g v x (M.RB U) (M.HB U) (base F B) z b δ K U.card (by exact card_pos.mpr hne)
    xn Rpos BS hz hz2 hb hK hδK large hδ GC GV VN Rank D E

/-- The normalized first-crossing rigidity for the actual integrable
law and the full panel, including arbitrary inactive sure labels. -/
theorem actual_integrable_crossing_rigidity {Ω:Type*}[MeasurableSpace Ω]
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
    ∀ z β δ K:ℝ,0<z → z^2=m → β^2=2/5 → 0<K → δ≤K → K<z/5 →
      z*(2/5-m*(1-hiddenOrder G/revealedOrder G))≤δ →
      S.Nonempty → 0<revealedOrder G →
      CrossingConclusion (fun r=>subsetAvg S r (fun T=>((T.card:ℝ)+1)*(revTest G (max B) (insert x T)-B)))
        (xAvg F B c S) z β δ K S.card:=by
  dsimp only
  intro z β δ K hz hz2 hβ hK hδK large hδ hne Rpos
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
    exfalso
    linarith only [hδ,large,hδK,hz]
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
    have R:=active_crossing_rigidity Q shape h.le (fun i hi=>ub i (Ss hi)) hne AP RPS z β δ K hz hz2 hβ hK hδK large δQ
    simpa only [Q,M,subsetV,actualRecurrences] using R

#print axioms actual_integrable_crossing_rigidity
#print axioms active_crossing_rigidity
end
end HeterogeneousSure
end OrderValue
