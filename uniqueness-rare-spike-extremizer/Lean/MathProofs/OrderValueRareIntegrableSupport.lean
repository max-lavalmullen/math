import MathProofs.OrderValueLimit

namespace OrderValue
open MeasureTheory Filter
noncomputable section

/-- Four capped expectations distinguish a two-point law from every
other integrable law. This can transfer support equality without
taking limits of discontinuous distribution functions. -/
theorem integral_stage_two_point_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (iy : Integrable Y P) {a b : ℝ} (ab : a<b)
    (ha : integralStage P Y a=∫ x,Y x ∂P)
    (hb : integralStage P Y b=b)
    (hj : integralStage P Y a+integralStage P Y b=
      2*integralStage P Y ((a+b)/2)) :
    ∀ᵐ x ∂P, Y x=a ∨ Y x=b := by
  let m := (a+b)/2
  let A := fun x => max (Y x) a
  let B := fun x => max (Y x) b
  let M := fun x => max (Y x) m
  have iA : Integrable A P := integrable_stage_max P iy a
  have iB : Integrable B P := integrable_stage_max P iy b
  have iM : Integrable M P := integrable_stage_max P iy m
  have yl : Y =ᵐ[P] A := (integral_eq_iff_of_ae_le iy iA
    (Eventually.of_forall fun x => le_max_left _ _)).mp ha.symm
  have yu : (fun _ : Ω => b) =ᵐ[P] B :=
    (integral_eq_iff_of_ae_le (integrable_const b) iB
      (Eventually.of_forall fun x => le_max_right _ _)).mp (by
        change (∫ _ : Ω,b ∂P)=integralStage P Y b
        rw [hb]
        simp)
  have pt (x : Ω) : 2*M x≤A x+B x := by
    dsimp [A,B,M,m]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    refine max_le ?_ ?_
    · linarith only [le_max_left (Y x) a,le_max_left (Y x) b]
    · linarith only [le_max_right (Y x) a,le_max_right (Y x) b]
  have J : (fun x => 2*M x) =ᵐ[P] (fun x => A x+B x) := by
    apply (integral_eq_iff_of_ae_le (iM.const_mul 2) (iA.add iB)
      (Eventually.of_forall pt)).mp
    change (∫ x,2*M x ∂P) = ∫ x,A x+B x ∂P
    rw [integral_const_mul,integral_add iA iB]
    exact hj.symm
  filter_upwards [yl,yu,J] with x hx lx E
  change Y x=max (Y x) a at hx
  change b=max (Y x) b at lx
  change 2*max (Y x) m=max (Y x) a+max (Y x) b at E
  rw [←hx,←lx] at E
  rcases le_total (Y x) m with h|h
  · rw [max_eq_right h] at E
    left
    dsimp [m] at E
    linarith only [E]
  · rw [max_eq_left h] at E
    right
    linarith only [E]

#print axioms integral_stage_two_point_support
end
end OrderValue
