import MathProofs.OrderValueActiveSecondOrder.ThirdOrderWeightedProfile
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderHighSurplus
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderConcavity
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderTransient
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderTransientSlack
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderPlateauRate
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

/-- All scalar ingredients retain their actual population semantics.
The eventual mesoscopic bound is allowed to choose any early rank. -/
structure ExactThirdOrderData (m:ℕ)(z b delta K lam:ℝ) where
  t : ℕ
  A : ℝ
  D : ℝ
  q : ℝ
  p : ℝ
  pfull : ℝ
  cap : ℝ
  baseline : ℝ
  Y : ℝ
  tpos : 1 ≤ t
  tmax : t ≤ m
  An : 0 ≤ A
  Dn : 0 ≤ D
  qn : 0 ≤ q
  bound : A/z+lam*z*q+lam*(D/z^3)+((t:ℝ)/z-b)^2/(2*((t:ℝ)/z)) ≤ 
    delta*((5/2)*(((m:ℝ)+1)*((m:ℝ)+2))/(m:ℝ)^2+90*K/z)-b
  pp : 1/(t:ℝ) ≤ p
  plateau : ∀ r:ℕ,t<r → r ≤ m → (m:ℝ)-(r:ℝ) ≤ 4*((r:ℝ)-(t:ℝ)) → (m:ℝ)/2 ≤ (m:ℝ)-(r:ℝ) → 
    p ≤ pfull ∧ pfull-1/(t:ℝ) ≤ 40*D/(m:ℝ)^2
  Yn : 0 ≤ Y
  basen : 0 ≤ baseline
  Ycost : 5/2*Y ≤ q
  basecost : 3/2*baseline ≤ q
  capn : 0 ≤ cap
  max_relation : cap=max 0 (pfull-baseline)
  transient : ∀ k:ℕ,2 ≤ t → 1 ≤ k → k<t-1 → 0<cap → 
    let s:ℝ:=1-Y/cap-(k:ℝ)/((m:ℝ)-(k:ℝ))
    0 ≤ s → ∃ P:ℝ,0 ≤ P ∧
      (k:ℝ)*(p-baseline-cap)+cap*(∑ j∈range k,s^(j+1)) ≤ P ∧
      (((t:ℝ)-(k:ℝ))/2)*(P+(k:ℝ)*(1/((t:ℝ)-1)-p)) ≤ A ∧
      (((m:ℝ)-(t:ℝ))*((m:ℝ)-(t:ℝ)+1)/2)*P/(t:ℝ) ≤ D

theorem integralStage_lipschitz {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω → ℝ)(ix:Integrable X P):
    ∀ a b:ℝ,a ≤ b → integralStage P X b ≤ integralStage P X a+(b-a):=by
  intro a b ab
  have E:=integral_stageLE P ix ix (e:=0) (by simp)
  have H:=E b a (b-a) (sub_nonneg.mpr ab) (by linarith)
  simpa only [zero_add] using H


variable {α:Type*}[DecidableEq α] {F:ℝ → ℝ}{c:α → NNReal}{B:ℝ}{U:Finset α}

theorem active_exact_third_order_data (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0 ≤ B)
    (bounds:∀ i∈U,(c i:ℝ) ≤ B)(hne:U.Nonempty)(active:∀ i∈U,B ≤ F (c i))
    (lip:∀ a b:ℝ,a ≤ b → F b ≤ F a+(b-a))
    (Rpos:0<M.RB U)(z b δ K lam:ℝ)(hz:0<z)(hz2:z^2=(U.card:ℝ))
    (bp:0<b)(hb:b^2=2/5)(hK:0<K)(δK:δ ≤ K)(large:K<z/5)
    (lp:0<lam)(lL:lam ≤ 2/5-K/z)
    (small:δ*((5/2)*(((U.card:ℝ)+1)*((U.card:ℝ)+2))/(U.card:ℝ)^2+90*K/z)-b ≤ lam*z/2)
    (hδ:z*(2/5-(U.card:ℝ)*(1-M.HB U/M.RB U)) ≤ δ):
    Nonempty (ExactThirdOrderData U.card z b δ K lam):=by
  let x:=xAvg F B c U
  let g (r:ℕ):=subsetAvg U r (subsetG M)
  let v (r:ℕ):=subsetAvg U r (subsetV M)
  let a (j:ℕ):ℝ:=subsetAvg U (min (j+1) U.card) (fun T=>F (top c T)-B)
  obtain ⟨xn,yn,L,C⟩:=active_average_bounds hF muB bounds U Subset.rfl hne active
  have BS:5/2*x ≤ base F B:=by unfold base;dsimp [x];linarith only [L,C,yn]
  have D:=averaged_D_sum M hF muB bounds U.card le_rfl
  have E:=averaged_E_sum M muB U.card le_rfl
  rw [subsetAvg_full] at D E
  unfold subsetD at D
  unfold subsetE at E
  have GC:∀ r:ℕ,1 ≤ r  →  r ≤ U.card  →  g r ≤ x:=by
    intro r rp rm
    exact averaged_G_le_x M hF muB active r (by omega) rm
  have GV:∀ r:ℕ,1 ≤ r  →  r ≤ U.card  →  g r ≤ v r:=fun r _ _=>averaged_G_le_V M r
  have VN:∀ r:ℕ,r ≤ U.card  →  0 ≤ v r:=fun r _=>averaged_V_nonneg_rank M r
  have Rank:∀ r s:ℕ,1 ≤ r  →  r ≤ s  →  s ≤ U.card  →  (s:ℝ)*v r ≤ (r:ℝ)*v s:=
    fun r s rp rs sm=>averaged_V_rank_ratio M hF muB active r s rp rs sm
  have monoSet:Monotone (fun T:Finset α=>F (top c T)-B):=by
    intro S T h
    exact sub_le_sub_right (hF.mono (top_mono c h)) B
  have rankMono:∀ r s:ℕ, r ≤ s  →  s ≤ U.card  → 
      subsetAvg U r (fun T=>F (top c T)-B) ≤ subsetAvg U s (fun T=>F (top c T)-B):=by
    intro r s rs
    induction s,rs using Nat.le_induction with
    | base=>intro _;rfl
    | succ s rs ih=>intro sm;exact (ih (by omega)).trans (subsetAvg_mono_rank U s sm _ monoSet)
  have amono:Monotone a:=by
    intro i j ij
    exact rankMono _ _ (min_le_min_right _ (by omega)) (min_le_right _ _)
  have ae (r:ℕ)(rm:r ≤ U.card):v r=∑ j∈range r,a j:=by
    dsimp [v]
    rw [averaged_V_sum M hF muB active r rm]
    apply sum_congr rfl
    intro j hj
    change subsetAvg U (j+1) _=subsetAvg U (min (j+1) U.card) _
    rw [min_eq_left (by have I:=mem_range.mp hj;omega)]
  obtain ⟨xp,t,ht,htm,vt,pre,An,Dn,en,Sn,slack,_,_⟩:=
    profile_weighted_slack_rigidity g v x (M.RB U) (M.HB U) (base F B) z b δ K lam U.card
      (card_pos.mpr hne) xn Rpos BS hz hz2 hb hK δK large lp.le lL hδ GC GV (fun r _ rm=>VN r rm) Rank D E
  let A:ℝ:=(U.card:ℝ)+1-(t:ℝ)/2-(∑ j∈range U.card,g (j+1))/x
  let D0:ℝ:=(∑ j∈range U.card,v (j+1))/x-((U.card:ℝ)*((U.card:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)
  let e:ℝ:=base F B-5/2*x
  let q:ℝ:=e/x
  let p:ℝ:=a (t-1)/x
  let pfull:ℝ:=a (U.card-1)/x
  let b0:ℝ:=max 0 (F (F 0)-B)/x
  let y (i:α):NNReal:=Real.toNNReal ((F (c i)-B)/x-b0)
  let C0:ℝ:=top y U
  let Y:ℝ:=average (fun i=>(y i:ℝ)) U
  change 0 ≤ A at An
  change 0 ≤ D0 at Dn
  change 0 ≤ e at en
  have qn:0 ≤ q:=div_nonneg en xp.le
  have tR:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have sq:0 ≤ ((t:ℝ)/z-b)^2/(2*((t:ℝ)/z)):=by positivity
  change A/z+lam*z*q+lam*(D0/z^3)+((t:ℝ)/z-b)^2/(2*((t:ℝ)/z)) ≤ _ at slack
  have Q:lam*z*q ≤ lam*z/2:=by
    linarith only [slack,small,sq,div_nonneg An hz.le,mul_nonneg lp.le (div_nonneg Dn (pow_nonneg hz.le 3))]
  have qhalf:q ≤ 1/2:=by
    apply (mul_le_mul_left (mul_pos lp hz)).mp
    linarith only [Q]
  have rigid:=active_price_rigidity hF muB bounds hne active
  have B3:B ≤ 3*x:=by
    have H:=rigid.2.2.2.2.2.1
    change B ≤ 2*x+2*e at H
    have J:e ≤ x/2:=by have J0:=(div_le_iff₀ xp).mp (by simpa [q] using qhalf : e/x ≤ 1/2);linarith only [J0]
    linarith only [H,J]
  have Ypair:=high_surplus_budget hF muB bounds hne active lip xp B3
  have Yi:∀ i, (y i:ℝ)=max 0 (surplus F B (c i)-max 0 (F (F 0)-B))/x:=by
    intro i
    dsimp [y,b0,surplus]
    rw [←sub_div]
    simpa only [zero_div,max_comm] using max_div_div_right xp.le (F (c i)-B-max 0 (F (F 0)-B)) 0
  have YE:Y=average (fun i=>max 0 (surplus F B (c i)-max 0 (F (F 0)-B))) U/x:=by
    dsimp [Y];simp only [Yi]
    unfold average
    rw [←sum_div];ring
  have YC:5/2*Y ≤ q:=by
    rw [YE,←mul_div_assoc]
    exact div_le_div_of_nonneg_right Ypair.1 xp.le
  have BC:3/2*b0 ≤ q:=by
    dsimp [b0,q];rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right Ypair.2 xp.le
  have cap:=high_surplus_cap U hne F c B x b0 xp hF.mono
  change C0=max 0 ((F (top c U)-B)/x-b0) ∧ ∀ i∈U,(y i:ℝ) ≤ C0 at cap
  have full:pfull=(F (top c U)-B)/x:=by
    dsimp [pfull,a]
    rw [show U.card-1+1=U.card by have :=card_pos.mpr hne;omega,min_self,subsetAvg_full]
  have capEq:C0=max 0 (pfull-b0):=by rw [full];exact cap.1
  have pac:∀ j,j+2 ≤ U.card-1 → a (j+2)+a j ≤ 2*a (j+1):=by
    intro j hj
    dsimp [a]
    rw [min_eq_left (by omega),min_eq_left (by omega),min_eq_left (by omega)]
    exact averaged_top_concave U F hF.mono c B (j+1) (by omega)
  have pp:1/(t:ℝ) ≤ p:=by
    have L:v t ≤ (t:ℝ)*a (t-1):=by
      rw [ae t htm]
      calc
        _ ≤ ∑ j∈range t,a (t-1):=sum_le_sum (fun j hj=>amono (by have J:=mem_range.mp hj;omega))
        _=_:=by simp [nsmul_eq_mul]
    apply (le_div_iff₀ xp).mpr
    have H:x/(t:ℝ) ≤ a (t-1):=(div_le_iff₀ tR).mpr (by nlinarith only [vt,L])
    simpa [p,div_eq_mul_inv,mul_comm] using H
  refine ⟨⟨t,A,D0,q,p,pfull,C0,b0,Y,ht,htm,An,Dn,qn,slack,pp,?_,?_,?_,YC,BC,?_,capEq,?_⟩⟩
  · intro r tr rm rat tail
    exact (effective_full_cap a v x U.card t r ht tr rm xp rat tail amono pac ae VN vt).2
  · exact average_nonneg _ U (fun i hi=>NNReal.coe_nonneg _)
  · exact div_nonneg (le_max_left _ _) xp.le
  · exact top_nonneg y U
  · intro k t2 k1 kt Cp
    dsimp only
    intro s0
    let s:ℝ:=1-Y/C0-(k:ℝ)/((U.card:ℝ)-(k:ℝ))
    let P:ℝ:=(k:ℝ)*p-v k/x
    have J:=transient_joint_slack a g v x U.card t k t2 htm k1 kt xp amono ae GC GV VN Rank vt (pre (t-1) (by omega) (by omega))
    have L:=averaged_transient_bound U hne F c y B x b0 C0 s xp Cp hF.mono cap.2 (by
      intro i hi
      dsimp [y]
      linarith [le_max_left ((F (c i)-B)/x-b0) 0]) k (by omega) s0 rfl
    have R: v k/x ≤ (k:ℝ)*(b0+C0)-C0*(∑ j∈range k,s^(j+1)):=by
      rw [ae k (by omega),sum_div]
      calc
        _ ≤ ∑ j∈range k,(b0+C0*(1-s^(j+1))):=by
          apply sum_le_sum;intro j hj
          dsimp [a];rw [min_eq_left (by have J:=mem_range.mp hj;omega)]
          have E:(subsetAvg U (j+1) (fun T=>F (top c T)-B))/x=
              subsetAvg U (j+1) (fun T=>(F (top c T)-B)/x):=by
            simp only [div_eq_mul_inv,mul_comm _ (x⁻¹),subsetAvg_mul]
          rw [E]
          exact L (j+1) (by omega) (by have J:=mem_range.mp hj;omega)
        _=∑ j∈range k,(b0+C0-C0*s^(j+1)):=by
          apply sum_congr rfl
          intro j hj
          ring
        _=_:=by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum]
    exact ⟨P,J.1,by dsimp [P];linarith only [R],J.2.2.1,J.2.2.2⟩


/-- Population data extracted from the actual order-information ratio,
including arbitrary inactive labels and an arbitrary nonnegative law. -/
theorem actual_integrable_exact_data {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω → ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0 ≤ X w)
    {n:ℕ}(c:Fin n → NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x → (c i:ℝ) ≤ (c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let S:=activeSet F B c U
    let m:ℝ:=S.card
    let G:=oneRandomStages F c x
    ∀ z β δ K lam:ℝ,0<z  →  z^2=m  →  0<β  →  β^2=2/5  →  0<K  →  δ ≤ K  →  K<z/5  → 
      0<lam  →  lam ≤ 2/5-K/z  → 
      δ*((5/2)*((m+1)*(m+2))/m^2+90*K/z)-β ≤ lam*z/2  → 
      z*(2/5-m*(1-hiddenOrder G/revealedOrder G)) ≤ δ  → 
      S.Nonempty  →  0<revealedOrder G  → 
      Nonempty (ExactThirdOrderData S.card z β δ K lam):=by
  dsimp only
  intro z β δ K lam hz hz2 bp hβ hK δK large lp lL small hδ hne Rpos
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let B:ℝ:=c b
  let S:=activeSet F B c U
  let G:=oneRandomStages F c x
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ) ≤ B:=by intro i hi;exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let M:=actualRecurrences F shape c x b bx U xu bu ub
  have allU:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by ext i;simp [U];tauto
  have Rval:M.RB U=revealedOrder G:=by
    change revTest G id (insert b (insert x U))=revealedOrder G
    rw [allU];simp [revealedOrder,revTest]
  have Hval:M.HB U=hiddenOrder G:=by
    change hidSet G (insert b (insert x U))=hiddenOrder G
    rw [allU];simp [hiddenOrder,hidSet]
  have RP:0<M.RB U:=Rval ▸ Rpos
  change z*(2/5-(S.card:ℝ)*(1-hiddenOrder G/revealedOrder G)) ≤ δ at hδ
  rw [←Rval,←Hval] at hδ
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M shape h ub U Subset.rfl
    rw [←E,div_self RP.ne',sub_self,mul_zero,sub_zero] at hδ
    exfalso
    linarith only [hδ,large,δK,hz]
  · have Ss:S⊆U:=active_subset U
    have Re:=rb_eq_prune M shape U Subset.rfl
    have He:=hb_ge_prune M shape ub U Subset.rfl
    change M.RB U=M.RB S at Re
    change M.HB S ≤ M.HB U at He
    have RPS:0<M.RB S:=Re ▸ RP
    have AP:∀ i∈S,B ≤ F (c i):=fun i hi=>(active_mem U i).mp hi |>.2
    let Q:Recurrences F c B S := ⟨M.H,M.R,M.HB,M.RB,
      fun T hs=>M.h_rec T (hs.trans Ss),fun T hs=>M.r_rec T (hs.trans Ss),
      fun T hs=>M.hb_rec T (hs.trans Ss),fun T hs=>M.rb_rec T (hs.trans Ss)⟩
    have I:=div_le_div_of_nonneg_right He RPS.le
    have J:=mul_le_mul_of_nonneg_left (sub_le_sub_left I 1) (show 0 ≤ (S.card:ℝ) from Nat.cast_nonneg _)
    have H:=mul_le_mul_of_nonneg_left (sub_le_sub_left J (2/5)) hz.le
    rw [Re] at hδ
    have δQ:z*(2/5-(S.card:ℝ)*(1-Q.HB S/Q.RB S)) ≤ δ:=H.trans hδ
    exact active_exact_third_order_data Q shape h.le (fun i hi=>ub i (Ss hi)) hne AP
      (integralStage_lipschitz P X ix) RPS z β δ K lam hz hz2 bp hβ hK δK large lp lL small δQ

#print axioms integralStage_lipschitz
#print axioms active_exact_third_order_data
#print axioms actual_integrable_exact_data
end
end HeterogeneousSure
end OrderValue
