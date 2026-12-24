import MathProofs.OrderValueRareJointRatioWitness
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

def mixStage (F:ℝ→ℝ→ℝ)(u:ℝ→ℝ)(lam e t:ℝ):ℝ:=
  F e t+e*(lam*(t-F e t)+u t)

def mixStageA (s da:ℝ)(u:ℝ→ℝ)(lam:ℝ):ℝ→ℝ→ℝ:=
  mixStage (jointStageARare s da) u lam

def mixStageB (s dl dc dq:ℝ)(u:ℝ→ℝ)(lam:ℝ):ℝ→ℝ→ℝ:=
  mixStage (jointStageB s dl dc dq) u lam

def highShiftStage (dh e t:ℝ):ℝ:=max (1+e*dh) t

def mixStageC (dh:ℝ)(u:ℝ→ℝ)(lam:ℝ):ℝ→ℝ→ℝ:=
  mixStage (highShiftStage dh) u lam

theorem rightJet_mixStage {f:ℝ→ℝ}{F:ℝ→ℝ→ℝ}{u:ℝ→ℝ}{v dv x dx:ℝ}
    (hf:RightJet f v dv)(hF:RightJet (fun e=>F e (f e)) x dx)(hu:Continuous u)(lam:ℝ):
    RightJet (fun e=>mixStage F u lam e (f e)) x (dx+lam*(v-x)+u v):=by
  have E:RightJet (fun e:ℝ=>e) 0 1:=by simpa using rightJet_affine 0 1
  have Q:=rightJet_mul E (rightJet_mul (rightJet_const lam) (rightJet_sub hf hF))
  have U:=rightJet_sub (rightJet_small_stage hf hu) hf
  have W:=rightJet_add (rightJet_add hF Q) U
  have W' := rightJet_rebase W (show _ = x by ring) (show _ = dx+lam*(v-x)+u v by ring)
  convert W' using 1
  funext e
  simp [mixStage]
  ring

/-- Scaled excess profiles of integrable laws obey the shape cone, including
the slope lower bound coming from monotonicity of the stage function. -/
theorem mixture_excess_properties {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(lam:ℝ)(hl:0≤lam):
    let u:=fun t=>lam*fourthExcess P X t
    Continuous u ∧ Antitone u ∧ ConvexOn ℝ (univ:Set ℝ) u ∧
      (∀ t,0≤u t) ∧ (∀ x y:ℝ,x≤y→u x-u y≤lam*(y-x)):=by
  refine ⟨continuous_const.mul (fourth_excess_continuous P X ix),?_,?_,?_,?_⟩
  · intro x y le
    exact mul_le_mul_of_nonneg_left (fourth_excess_antitone P X ix le) hl
  · have C:=fourth_excess_convex P X ix
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    have H:=C.2 hx hy ha hb hab
    simp only [smul_eq_mul] at H ⊢
    calc
      _≤lam*(a*fourthExcess P X x+b*fourthExcess P X y):=mul_le_mul_of_nonneg_left H hl
      _=_:=by ring
  · intro t
    exact mul_nonneg hl (fourth_excess_nonneg P X t)
  · intro x y xy
    have K:integralStage P X x ≤ integralStage P X y:=by
      unfold integralStage
      exact integral_mono (integrable_stage_max P ix x) (integrable_stage_max P ix y)
        (fun w=>max_le_max_left (X w) xy)
    rw [fourth_excess_stage P X ix,fourth_excess_stage P X ix] at K
    have L:fourthExcess P X x-fourthExcess P X y≤y-x:=by linarith
    have W:=mul_le_mul_of_nonneg_left L hl
    dsimp
    linarith only [W]

theorem mixture_stage_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(F:ℝ→ℝ→ℝ)(lam e t:ℝ):
    mixStage F (fun t=>lam*fourthExcess P X t) lam e t
      =(1-e*lam)*F e t+e*lam*integralStage P X t:=by
  unfold mixStage
  rw [fourth_excess_stage P X ix]
  ring

#print axioms rightJet_mixStage
#print axioms mixture_excess_properties
#print axioms mixture_stage_actual
end
end OrderValue
