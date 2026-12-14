import MathProofs.SequentialGaussianStateAppendix
import MathProofs.SequentialComplexDiskBounds

/-! Complex extensions of the four actual Appendix integrands. No assumed
regularity: differentiability follows from the two nonzero denominators. -/
open scoped Topology
open Set Filter MeasureTheory Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1200000

def complexPhi (z : ℂ) : ℂ :=
  Complex.exp (-z^2/2)/(Real.sqrt (2*Real.pi):ℝ)

def complexForecast (b w u z : ℂ) : ℂ :=
  Complex.sinh (b*u*z) /
    (2*(Complex.cosh (b*u*z)+(1-w)/w*Complex.exp (b^2*u^2/2)))

def complexAppendixKernel (i : Fin 4) (a b w u z : ℂ) : ℂ :=
  let p := complexPhi (z-a*u)
  let n := complexPhi (z+a*u)
  let k := a*u*z
  let C := Complex.cosh k
  let T := Complex.sinh k/C
  let d := complexForecast b w u z
  let D := T/2-d
  let D₁ := u*z/(2*C^2)
  let D₂ := -((u*z)^2)*T/C^2
  let K₀ := p+n
  let K₁ := u*((z-a*u)*p-(z+a*u)*n)
  let K₂ := u^2 * (((z-a*u)^2-1)*p+((z+a*u)^2-1)*n)
  if i = 0 then 2*u*K₀*D^2
  else if i = 1 then 2*u*(K₁*D^2+2*K₀*D*D₁)
  else if i = 2 then 2*u*(K₂*D^2+4*K₁*D*D₁+2*K₀*(D₁^2+D*D₂))
  else 2*u*(p*(1/2-d)^2+n*(-1/2-d)^2)

def realAppendixKernel (i : Fin 4) (a b w u z : ℝ) : ℝ :=
  if hi : i.val < 3 then 2*u*positiveLossJet ⟨i.val,hi⟩ a b w u z
  else appendixStateKernel a b w u z

theorem complexPhi_ofReal (z : ℝ) : complexPhi z = (phi z : ℂ) := by
  simp only [complexPhi,phi,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem complexForecast_ofReal (b w u z : ℝ) (hu : 0 ≤ u) :
    complexForecast b w u z = (saddleForecast b w (u^2) z : ℂ) := by
  simp only [complexForecast,saddleForecast,Real.sqrt_sq hu,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_exp,Complex.ofReal_sinh,Complex.ofReal_cosh,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_mul,Complex.ofReal_add]

theorem complexAppendixKernel_ofReal (i : Fin 4) (a b w u z : ℝ) (hu : 0 ≤ u) :
    complexAppendixKernel i a b w u z = (realAppendixKernel i a b w u z : ℂ) := by
  unfold realAppendixKernel complexAppendixKernel positiveLossJet appendixStateKernel
  fin_cases i <;> norm_num [positiveLossJet,lossJet₀,lossJet₁,lossJet₂,observationJet₀,observationJet₁,
    observationJet₂,shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,oracleJet₁,oracleJet₂,
    Complex.ofReal_tanh,Complex.tanh_eq_sinh_div_cosh,complexForecast_ofReal,hu] <;>
    try simp only [←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_neg,
      complexPhi_ofReal] <;> try push_cast <;> ring <;> simp

private theorem differentiable_complexPhi : Differentiable ℂ complexPhi := by
  unfold complexPhi
  fun_prop

theorem differentiableAt_complexForecast {U Z : ℂ → ℂ} {x b w : ℂ}
    (hU : DifferentiableAt ℂ U x) (hZ : DifferentiableAt ℂ Z x)
    (hd : (2:ℂ)*(Complex.cosh (b*U x*Z x)+(1-w)/w*Complex.exp (b^2*(U x)^2/2)) ≠ 0) :
    DifferentiableAt ℂ (fun t ↦ complexForecast b w (U t) (Z t)) x := by
  unfold complexForecast
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

theorem differentiableAt_complexAppendixKernel (i : Fin 4) {U Z : ℂ → ℂ}
    {x b w a : ℂ} (hU : DifferentiableAt ℂ U x) (hZ : DifferentiableAt ℂ Z x)
    (hd : (2:ℂ)*(Complex.cosh (b*U x*Z x)+(1-w)/w*Complex.exp (b^2*(U x)^2/2)) ≠ 0)
    (hc : Complex.cosh (a*U x*Z x) ≠ 0) :
    DifferentiableAt ℂ (fun t ↦ complexAppendixKernel i a b w (U t) (Z t)) x := by
  have hDF := differentiableAt_complexForecast hU hZ hd
  have hφ1 : DifferentiableAt ℂ (fun t ↦ complexPhi (Z t-a*U t)) x :=
    differentiable_complexPhi.differentiableAt.comp x (by fun_prop)
  have hφ2 : DifferentiableAt ℂ (fun t ↦ complexPhi (Z t+a*U t)) x :=
    differentiable_complexPhi.differentiableAt.comp x (by fun_prop)
  have hC2 : Complex.cosh (a*U x*Z x)^2 ≠ 0 := pow_ne_zero _ hc
  have h2C2 : 2*Complex.cosh (a*U x*Z x)^2 ≠ 0 := mul_ne_zero (by norm_num) hC2
  unfold complexAppendixKernel
  split_ifs <;> dsimp only <;> fun_prop (disch := first | assumption | norm_num)

#print axioms complexAppendixKernel_ofReal
#print axioms differentiableAt_complexAppendixKernel
end
end MathProofs.SequentialRobustLearning
