import MathProofs.OrderValueFourthDirectionGap
namespace OrderValue
open MeasureTheory Filter Set
noncomputable section
set_option maxHeartbeats 1500000

def fourthExcess {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)(X:Ω→ℝ)(t:ℝ):ℝ:=
  ∫ x,max (X x-t) 0 ∂P

theorem fourth_excess_stage {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(t:ℝ):
    integralStage P X t=t+fourthExcess P X t:=by
  have I:Integrable (fun x=>max (X x-t) 0) P:=
    integrable_stage_max P (ix.sub (integrable_const t)) 0
  unfold integralStage fourthExcess
  calc
    _ = ∫ x,t+max (X x-t) 0 ∂P:=by
      apply integral_congr_ae
      filter_upwards with x
      rcases le_total (X x) t with H|H
      · rw [max_eq_right H,max_eq_right (sub_nonpos.mpr H),add_zero]
      · rw [max_eq_left H,max_eq_left (sub_nonneg.mpr H)];ring
    _ = _ :=by
      rw [show (∫ x,t+max (X x-t) 0 ∂P)=(∫ _ : Ω,t ∂P)+(∫ x,max (X x-t) 0 ∂P) from
        integral_add (integrable_const t) I,integral_const]
      simp

theorem fourth_excess_mean {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)
    (X:Ω→ℝ)(nx:∀ᵐ x ∂P,0≤X x):
    fourthExcess P X 0=∫ x,X x ∂P:=by
  unfold fourthExcess
  apply integral_congr_ae
  filter_upwards [nx] with x hx
  simp [max_eq_left hx]

theorem fourth_excess_antitone {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P):
    Antitone (fourthExcess P X):=by
  intro t v ht
  unfold fourthExcess
  apply integral_mono_ae
    (integrable_stage_max P (ix.sub (integrable_const v)) 0)
    (integrable_stage_max P (ix.sub (integrable_const t)) 0)
  exact Eventually.of_forall (fun x=>max_le_max_right _ (sub_le_sub_left ht _))

theorem fourth_excess_nonneg {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)(X:Ω→ℝ)(t:ℝ):
    0≤fourthExcess P X t:=integral_nonneg (fun _=>le_max_right _ _)

theorem fourth_law_gap {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(nx:∀ᵐ x ∂P,0≤X x)
    (hmean:(∫ x,X x ∂P)≤1/4):
    let s:=Real.sqrt (102:ℝ)
    h4F (dirA s) (dirB s) dirC (integralStage P X)
      -(267+4*s)/321*r4F (dirA s) (dirB s) dirC (integralStage P X)≥
      ((s-6)/132)*(∫ x,X x ∂P):=by
  let s:=Real.sqrt (102:ℝ)
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have s0:0≤s:=Real.sqrt_nonneg _
  have sl:(10099504938:ℝ)/10^9≤s:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤(10099504938:ℝ)/10^9-s by linarith)]
  have su:s≤(10099504939:ℝ)/10^9:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤s-(10099504939:ℝ)/10^9 by linarith)]
  let u:=fourthExcess P X
  have U:Antitone u:=fourth_excess_antitone P X ix
  have Z:u 0=∫ x,X x ∂P:=fourth_excess_mean P X nx
  have B:∀ t,0≤t→0≤u t ∧ u t≤1/4:=by
    intro t ht
    exact ⟨fourth_excess_nonneg P X t,(U ht).trans (Z.symm ▸ hmean)⟩
  have G:=fourth_direction_gap s hr sl su u B (fun t v _ h=>U h)
  have E:integralStage P X=dirD u:=by
    funext t
    exact fourth_excess_stage P X ix t
  change h4F (dirA s) (dirB s) dirC (integralStage P X)-
    (267+4*s)/321*r4F (dirA s) (dirB s) dirC (integralStage P X)≥_
  rw [E,←Z]
  have F:((89:ℝ)/107)+((4:ℝ)/321)*s=(267+4*s)/321:=by ring
  have K:((-1:ℝ)/22)+((1:ℝ)/132)*s=(s-6)/132:=by ring
  rw [F,K] at G
  exact G

#print axioms fourth_excess_stage
#print axioms fourth_excess_antitone
#print axioms fourth_law_gap
end
end OrderValue
