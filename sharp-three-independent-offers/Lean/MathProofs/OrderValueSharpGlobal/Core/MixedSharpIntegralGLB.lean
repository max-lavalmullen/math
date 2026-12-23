import MathProofs.OrderValueSharpGlobal.Core.MixedSharpConditional
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

def integralOrderRatios : Set ℝ := {r | ∃ (P Q S : Measure ℝ),
  ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (_ : IsProbabilityMeasure S),
    ∃ (X Y Z : ℝ → ℝ), Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      Integrable X P ∧ Integrable Y Q ∧ Integrable Z S ∧
      (∀ᵐ x ∂P, 0≤X x) ∧ (∀ᵐ y ∂Q, 0≤Y y) ∧ (∀ᵐ z ∂S, 0≤Z z) ∧
      0<rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      r=hF (integralStage P X) (integralStage Q Y) (integralStage S Z) /
        rF (integralStage P X) (integralStage Q Y) (integralStage S Z)}

theorem integral_ratios_eq_finite : integralOrderRatios = finiteOrderRatios := by
  ext r
  constructor
  · intro h
    obtain ⟨P,Q,S,p,q,s,X,Y,Z,hx,hy,hz,ix,iy,iz,px,py,pz,hR,hr⟩ := h
    obtain ⟨A,B,C,_,_,_,H,R⟩ := integral_three_exact_four_point_ae P Q S X Y Z hx hy hz ix iy iz px py pz
    rw [←H,←R,hF_stop,rF_stop,hiddenThree_value,revealedThree_value] at hr
    rw [←R,rF_stop,revealedThree_value] at hR
    exact ⟨4,4,4,A,B,C,hR,hr⟩
  · intro h
    obtain ⟨n,m,k,X,Y,Z,hR,hr⟩ := h
    have hm : Measurable nonnegId := measurable_id.max measurable_const
    have hp : ∀ x : ℝ, 0 ≤ nonnegId x := fun _ => le_max_right _ _
    refine ⟨atomicMeasure X,atomicMeasure Y,atomicMeasure Z,inferInstance,inferInstance,inferInstance,
      nonnegId,nonnegId,nonnegId,hm,hm,hm,integrable_atomic X _,integrable_atomic Y _,integrable_atomic Z _,
      Filter.Eventually.of_forall hp,Filter.Eventually.of_forall hp,Filter.Eventually.of_forall hp,?_,?_⟩
    · simpa only [atomic_nonnegId_stage,rF_stop,revealedThree_value] using hR
    · simpa only [atomic_nonnegId_stage,hF_stop,rF_stop,hiddenThree_value,revealedThree_value] using hr

theorem integral_order_ratio_glb_of_mixed_cover (root : MixedCoverBox unit) :
    IsGLB integralOrderRatios optRetain := by
  rw [integral_ratios_eq_finite]
  exact finite_order_ratio_glb_of_mixed_cover root

theorem integral_order_infimum_not_attained (root : MixedCoverBox unit) :
    optRetain ∉ integralOrderRatios := by
  rw [integral_ratios_eq_finite]
  exact finite_order_infimum_not_attained root

#print axioms integral_ratios_eq_finite
#print axioms integral_order_ratio_glb_of_mixed_cover
#print axioms integral_order_infimum_not_attained
end
end SharpIntervals
