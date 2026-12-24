import MathProofs.OrderValueFourthDirectionLaw
import Mathlib.Analysis.Convex.Slope
namespace OrderValue
open MeasureTheory Filter Set Topology
noncomputable section

theorem fourth_excess_continuous {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P):Continuous (fourthExcess P X):=by
  have K:stageLE (integralStage P X) (integralStage P X) 0 :=
    integral_stageLE P ix ix (by simp)
  have L:LipschitzWith 1 (integralStage P X):=by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    constructor
    · have h:=K y x |x-y| (abs_nonneg _) (by linarith [neg_abs_le (x-y)])
      linarith
    · have h:=K x y |x-y| (abs_nonneg _) (by linarith [le_abs_self (x-y)])
      linarith
  have E:fourthExcess P X=fun t=>integralStage P X t-t :=by
    funext t
    rw [fourth_excess_stage P X ix]
    ring
  rw [E]
  exact L.continuous.sub continuous_id

theorem fourth_excess_convex {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P):ConvexOn ℝ (univ:Set ℝ) (fourthExcess P X):=by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have IX:Integrable (fun w=>max (X w-x) 0) P:=integrable_stage_max P (ix.sub (integrable_const x)) 0
  have IY:Integrable (fun w=>max (X w-y) 0) P:=integrable_stage_max P (ix.sub (integrable_const y)) 0
  have IZ:Integrable (fun w=>max (X w-(a*x+b*y)) 0) P:=integrable_stage_max P (ix.sub (integrable_const (a*x+b*y))) 0
  have M (w:Ω):max (X w-(a*x+b*y)) 0≤a*max (X w-x) 0+b*max (X w-y) 0:=by
    apply max_le
    · have K:=mul_le_mul_of_nonneg_left (le_max_left (X w-x) 0) ha
      have L:=mul_le_mul_of_nonneg_left (le_max_left (X w-y) 0) hb
      calc
        X w-(a*x+b*y)=a*(X w-x)+b*(X w-y):=by nlinarith only [show (a+b)*X w=X w by rw [hab,one_mul]]
        _≤_:=add_le_add K L
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have J:=integral_mono IZ ((IX.const_mul a).add (IY.const_mul b)) M
  change (∫ w,max (X w-(a*x+b*y)) 0 ∂P) ≤ (∫ w,a*max (X w-x) 0+b*max (X w-y) 0 ∂P) at J
  rw [integral_add (IX.const_mul a) (IY.const_mul b),integral_const_mul,integral_const_mul] at J
  exact J

theorem fourth_normalized_excess_properties {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(nx:∀ᵐ w ∂P,0≤X w)
    (hp:0<∫ w,X w ∂P):
    let g:=fun t=>fourthExcess P X t/(∫ w,X w ∂P)
    Continuous g ∧ ConvexOn ℝ (univ:Set ℝ) g ∧ Antitone g ∧
      (∀ t,0≤g t) ∧ g 0=1 :=by
  let m:=∫ w,X w ∂P
  change Continuous (fun t=>fourthExcess P X t/m) ∧ ConvexOn ℝ (univ:Set ℝ) (fun t=>fourthExcess P X t/m) ∧ _
  refine ⟨(fourth_excess_continuous P X ix).div_const _,?_,?_,?_,?_⟩
  · have C:=fourth_excess_convex P X ix
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    have H:=C.2 hx hy ha hb hab
    simp only [smul_eq_mul] at H ⊢
    calc
      _≤(a*fourthExcess P X x+b*fourthExcess P X y)/m:=div_le_div_of_nonneg_right H hp.le
      _=_:=by ring
  · intro x y hxy
    exact div_le_div_of_nonneg_right (fourth_excess_antitone P X ix hxy) hp.le
  · intro t
    exact div_nonneg (fourth_excess_nonneg P X t) hp.le
  · dsimp [m];rw [fourth_excess_mean P X nx,div_self (ne_of_gt hp)]

#print axioms fourth_normalized_excess_properties
end
end OrderValue
