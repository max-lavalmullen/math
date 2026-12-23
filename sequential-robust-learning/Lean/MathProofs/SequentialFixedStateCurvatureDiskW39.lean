import MathProofs.SequentialFixedStateCurvatureShiftW39
import MathProofs.SequentialShiftStateDiskW38

open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1400000

def complexMixPositiveW39 (b w u z : ℂ) : ℂ :=
  Complex.cosh (b*u*z)/(Complex.cosh (b*u*z)+(1-w)/w*Complex.exp (b^2*u^2/2))

def complexFixedStateWeightW39 (b w u z : ℂ) : ℂ :=
  let D := 2*complexForecast b w u z
  b*u^3*(1-D)*(complexMixPositiveW39 b w u z-D^2)

def complexShiftedFixedFirstW39 (a b w u z : ℂ) : ℂ :=
  u*z*complexPhi z*(complexFixedStateWeightW39 b w u (z+a*u)-
    complexFixedStateWeightW39 b w u (-z+a*u))

theorem realMixPositive_normalized_w39 (b w u z : ℝ) (hw : w ∈ Ioo 0 1) :
    Real.cosh (b*u*z)/(Real.cosh (b*u*z)+(1-w)/w*Real.exp (b^2*u^2/2)) =
      riskMixPositive b w u z := by
  let C := Real.cosh (b*u*z)
  let K := Real.exp (b^2*u^2/2)
  let L := Real.exp (-(b^2*u^2/2))
  have hK : 0 < K := Real.exp_pos _
  have hL : 0 < L := Real.exp_pos _
  have hKL : K*L=1 := by dsimp [K,L]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hC : 0 < C := Real.cosh_pos _
  have hW : 0 < w := hw.1
  let D := C+(1-w)/w*K
  have hK' : 0 ≤ (1-w)/w*K :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hW.le) hK.le
  have hD : 0 < D := add_pos_of_pos_of_nonneg hC hK'
  have hE : w*L*D = 1-w+w*(L*C) := by
    dsimp [D]
    field_simp [hW.ne']
    linear_combination (w*(1-w))*hKL
  change C/D = (w*(L*C))/(1-w+w*(L*C))
  rw [←hE]
  field_simp [hD.ne',hL.ne',hW.ne'] <;> ring

theorem complexMixPositive_ofReal_w39 (b w u z : ℝ) (hw : w ∈ Ioo 0 1) :
    complexMixPositiveW39 b w u z = (riskMixPositive b w u z : ℂ) := by
  rw [←realMixPositive_normalized_w39 b w u z hw]
  unfold complexMixPositiveW39
  push_cast <;> rfl

theorem complexFixedStateWeight_ofReal_w39 (b w u z : ℝ) (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    complexFixedStateWeightW39 b w u z = (fixedStateWeight b w u z : ℂ) := by
  unfold complexFixedStateWeightW39
  rw [complexMixPositive_ofReal_w39 _ _ _ _ hw,complexForecast_ofReal _ _ _ _ hu,
    saddleForecast_riskMixRatio hu hw]
  simp [fixedStateWeight,negShiftStateJet,zero_mul]
  ring

theorem complexShiftedFixedFirst_ofReal_w39 (a b w u z : ℝ) (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    complexShiftedFixedFirstW39 a b w u z = (shiftedFixedStateFirstW39 a b w u z : ℂ) := by
  unfold complexShiftedFixedFirstW39 shiftedFixedStateFirstW39
  rw [show (z:ℂ)+(a:ℂ)*(u:ℂ)=((z+a*u:ℝ):ℂ) by push_cast; rfl]
  rw [show -(z:ℂ)+(a:ℂ)*(u:ℂ)=((-z+a*u:ℝ):ℂ) by push_cast; rfl]
  rw [complexFixedStateWeight_ofReal_w39 _ _ _ _ hu hw,
    complexFixedStateWeight_ofReal_w39 _ _ _ _ hu hw,complexPhi_ofReal]
  push_cast
  rfl

private theorem differentiableAt_complexFixedStateWeight_w39 {U Y : ℂ → ℂ} {x b w : ℂ}
    (hU : DifferentiableAt ℂ U x) (hY : DifferentiableAt ℂ Y x)
    (hd : (2:ℂ)*(Complex.cosh (b*U x*Y x)+(1-w)/w*Complex.exp (b^2*(U x)^2/2)) ≠ 0) :
    DifferentiableAt ℂ (fun t ↦ complexFixedStateWeightW39 b w (U t) (Y t)) x := by
  have hF := differentiableAt_complexForecast hU hY hd
  have hM : DifferentiableAt ℂ (fun t ↦ complexMixPositiveW39 b w (U t) (Y t)) x := by
    unfold complexMixPositiveW39
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (right_ne_zero_of_mul hd)
  unfold complexFixedStateWeightW39
  dsimp only
  fun_prop (disch := first | assumption | norm_num)

theorem differentiableAt_complexShiftedFixedFirst_w39 {U Z : ℂ → ℂ} {x : ℂ} {a b w : ℝ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (hU : DifferentiableAt ℂ U x) (hZ : DifferentiableAt ℂ Z x) (h : ShiftStateDiskW38 (U x) (Z x)) :
    DifferentiableAt ℂ (fun t ↦ complexShiftedFixedFirstW39 a b w (U t) (Z t)) x := by
  have hplus := differentiableAt_complexFixedStateWeight_w39 hU
    (by fun_prop : DifferentiableAt ℂ (fun t ↦ Z t+(a:ℂ)*U t) x)
    (shiftedForecast_nonzero_w38 ha hb hw h)
  have hminus := differentiableAt_complexFixedStateWeight_w39 hU
    (by fun_prop : DifferentiableAt ℂ (fun t ↦ -Z t+(a:ℂ)*U t) x)
    (shiftedForecast_nonzero_w38 ha hb hw h.flip)
  have hp : DifferentiableAt ℂ (fun t ↦ complexPhi (Z t)) x := by unfold complexPhi; fun_prop
  unfold complexShiftedFixedFirstW39
  fun_prop

#print axioms complexShiftedFixedFirst_ofReal_w39
#print axioms differentiableAt_complexShiftedFixedFirst_w39
end
end MathProofs.SequentialRobustLearning
