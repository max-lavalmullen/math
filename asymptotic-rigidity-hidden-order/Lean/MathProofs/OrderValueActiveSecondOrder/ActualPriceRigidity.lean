import MathProofs.OrderValueActiveSecondOrder.ActualUpper
import MathProofs.OrderValueActiveSecondOrder.PriceRigidity
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- The expected capped amount is exactly the defect between the affine
stage and the actual stop-loss stage. -/
theorem integral_min_defect {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)(a:ℝ):
    (∫ w,min (X w) a ∂P)=integralStage P X 0+a-integralStage P X a:=by
  have Z:integralStage P X 0=∫ w,X w ∂P:=by
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [px] with w hw
    exact max_eq_left hw
  rw [Z]
  unfold integralStage
  have C:Integrable (fun _ : Ω=>a) P:=integrable_const _
  have A:=integrable_stage_max P ix a
  have H:(fun w=>min (X w) a)=(fun w=>X w+a-max (X w) a):=by
    funext w
    rcases le_total (X w) a with h|h
    · rw [min_eq_left h,max_eq_right h];ring
    · rw [min_eq_right h,max_eq_left h];ring
  rw [H]
  have I:=integral_sub (ix.add C) A
  change (∫ w,X w+a-max (X w) a ∂P)=(∫ w,X w+a ∂P)-(∫ w,max (X w) a ∂P) at I
  have J:=integral_add ix C
  change (∫ w,X w+a ∂P)=(∫ w,X w ∂P)+(∫ _ : Ω,a ∂P) at J
  rw [I,J,integral_const]
  simp

/-- Actual capped first moment, and L1 deterministic-price concentration,
for any panel with positive scaled loss. Inactive labels are allowed. -/
theorem actual_integrable_price_rigidity {Ω:Type*}[MeasurableSpace Ω]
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
    let d:=xAvg F B c S
    let e:=base F B-5/2*d
    ∀ l:ℝ,0<l → l≤m*(1-hiddenOrder G/revealedOrder G) → S.Nonempty → 0<revealedOrder G →
      0<d ∧ 0≤e ∧ e≤d*(m^2/(((m+1)*(m+2))*l)-5/2) ∧
      d≤F 0 ∧ F 0≤d+2*e ∧ 2*d≤B ∧ B≤2*d+2*e ∧ 3*d≤F B ∧ F B≤3*d+2*e ∧
      0≤yAvg F B c S ∧ yAvg F B c S≤2*e/3 ∧
      (∀ i∈S,d≤(c i:ℝ)) ∧ average (fun i=>|(c i:ℝ)-F 0|) S≤4*e ∧
      (∫ w,min (X w) (F 0) ∂P)≤4*e:=by
  dsimp only
  intro l lp loss hne Rpos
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
  change l≤(S.card:ℝ)*(1-hiddenOrder G/revealedOrder G) at loss
  rw [←Rval,←Hval] at loss
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M shape h ub U Subset.rfl
    rw [←E,div_self RP.ne',sub_self,mul_zero] at loss
    exfalso
    linarith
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
    rw [Re] at loss
    have lQ:l≤(S.card:ℝ)*(1-Q.HB S/Q.RB S):=loss.trans J
    have r:=active_excess_from_loss Q shape h.le (fun i hi=>ub i (Ss hi)) hne AP RPS l lp lQ
    obtain ⟨en,_,A,C,D,E,G1,G2,Y1,Y2,Clo,L1⟩:=active_price_rigidity shape h.le (fun i hi=>ub i (Ss hi)) hne AP
    have lip:∀ a b:ℝ,a≤b → F b≤F a+(b-a):=by
      intro a b hab
      have H:=integral_stageLE P ix ix (e:=0) (by simp : (∫ w,|(X w)-(X w)| ∂P)≤0)
      have T:=H b a (b-a) (sub_nonneg.mpr hab) (by linarith)
      simpa only [zero_add] using T
    have R:=active_stage_rigidity shape h.le (fun i hi=>ub i (Ss hi)) hne AP lip
    have defect:=integral_min_defect P X ix px (F 0)
    change (∫ w,min (X w) (F 0) ∂P)=F 0+F 0-F (F 0) at defect
    refine ⟨r.1,en,r.2,A,C,D,E,G1,G2,Y1,Y2,Clo,L1,?_⟩
    rw [defect]
    linarith only [R.2.2]

theorem integrable_stage_min {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsFiniteMeasure P](X:Ω→ℝ)(ix:Integrable X P)(a:ℝ):
    Integrable (fun w=>min (X w) a) P:=by
  have E:(fun w=>min (X w) a)=(fun w=>X w+a-max (X w) a):=by
    funext w
    rcases le_total (X w) a with h|h
    · rw [min_eq_left h,max_eq_right h];ring
    · rw [min_eq_right h,max_eq_left h];ring
  rw [E]
  exact (ix.add (integrable_const a)).sub (integrable_stage_max P ix a)

/-- Capped first moment at any fixed multiple of the mean: a quantitative
escape criterion not relying on the distribution having finite support. -/
theorem capped_integral_scale {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    (μ A:ℝ)(μ0:0≤μ)(A1:1≤A):
    (∫ w,min (X w) (A*μ) ∂P)≤A*(∫ w,min (X w) μ ∂P):=by
  have I:=integrable_stage_min P X ix (A*μ)
  have J:Integrable (fun w=>A*min (X w) μ) P:=(integrable_stage_min P X ix μ).const_mul A
  have K:∀ᵐ w ∂P,min (X w) (A*μ)≤A*min (X w) μ:=by
    filter_upwards [px] with w hw
    rcases le_total (X w) μ with h|h
    · rw [min_eq_left h]
      have H:=mul_le_mul_of_nonneg_right A1 hw
      exact (min_le_left _ _).trans (by simpa using H)
    · rw [min_eq_right h]
      exact min_le_right _ _
  have E:=integral_mono_ae I J K
  rwa [integral_const_mul] at E

#print axioms integrable_stage_min
#print axioms capped_integral_scale
#print axioms integral_min_defect
#print axioms actual_integrable_price_rigidity
end
end HeterogeneousSure
end OrderValue
