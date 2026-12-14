import MathProofs.SequentialGapEntropyFluxW33
import MathProofs.SequentialGaussianFactoredSlope

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2400000

def slopeCorrEntropy (w x : ℝ) : ℝ :=
  x*Real.log x-gapMix w x*Real.log (gapMix w x)/w

def slopeEntropyLog (w x : ℝ) : ℝ := Real.log x-Real.log (gapMix w x)
def slopeEntropyLogD (w x : ℝ) : ℝ := 1/x-w/gapMix w x

theorem slopeEntropyLog_hasDerivAt {w x : ℝ} (hw : w ∈ Ioo 0 1) (hx : 0 < x) :
    HasDerivAt (slopeEntropyLog w) (slopeEntropyLogD w x) x := by
  have hu := hasDerivAt_id x
  have hm : HasDerivAt (gapMix w) w x := by
    change HasDerivAt (fun v : ℝ ↦ (1-w) + w*v) w x
    simpa only [id_eq,mul_one] using (hu.const_mul w).const_add (1-w)
  have h := (Real.hasDerivAt_log hx.ne').sub
    ((Real.hasDerivAt_log (gapMix_pos hw hx).ne').comp x hm)
  convert h using 1
  unfold slopeEntropyLogD
  rw [one_div,div_eq_mul_inv,mul_comm w]

theorem slopeCorrEntropy_hasDerivAt {w x : ℝ} (hw : w ∈ Ioo 0 1) (hx : 0 < x) :
    HasDerivAt (slopeCorrEntropy w) (slopeEntropyLog w x) x := by
  have hu := hasDerivAt_id x
  have hm : HasDerivAt (gapMix w) w x := by
    change HasDerivAt (fun v : ℝ ↦ (1-w) + w*v) w x
    simpa only [id_eq,mul_one] using (hu.const_mul w).const_add (1-w)
  have hp := (gapMix_pos hw hx).ne'
  have h := (hu.mul (Real.hasDerivAt_log hx.ne')).sub
    ((hm.mul ((Real.hasDerivAt_log hp).comp x hm)).div_const w)
  convert h using 1
  dsimp [slopeEntropyLog]
  field_simp [hp,hw.1.ne',hx.ne']
  ring

theorem gapLikelihoodOdd_time_deriv (b u z : ℝ) :
    HasDerivAt (fun t ↦ gapLikelihoodOdd b t z)
      (b*(z*gapLikelihood b u z-b*u*gapLikelihoodOdd b u z)) u := by
  have he := (((hasDerivAt_id u).pow 2).const_mul (b^2)).div_const 2
  have hc := (Real.hasDerivAt_sinh (b*u*z)).comp u (((hasDerivAt_id u).const_mul b).mul_const z)
  convert he.neg.exp.mul hc using 1 <;> simp [gapLikelihood, gapLikelihoodOdd] <;> ring

private theorem slopeLike_phase (b u z : ℝ) :
    let r := Real.exp (-(b*u*z))
    let e := 2*r*Real.exp (b^2*u^2/2)
    gapLikelihood b u z = (1+r^2)/e ∧ gapLikelihoodOdd b u z = (1-r^2)/e := by
  dsimp only
  let r := Real.exp (-(b*u*z))
  let T := Real.exp (b^2*u^2/2)
  have hR : r ≠ 0 := (Real.exp_pos _).ne'
  have hT : T ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Real.exp (b*u*z) = r⁻¹ := by simp [r,Real.exp_neg]
  have h2 : Real.exp (-(b^2*u^2/2)) = T⁻¹ := by simp [T,Real.exp_neg]
  change gapLikelihood b u z = (1+r^2)/(2*r*T) ∧ gapLikelihoodOdd b u z = (1-r^2)/(2*r*T)
  constructor <;> simp only [gapLikelihood,gapLikelihoodOdd,Real.cosh_eq,Real.sinh_eq,h1,h2] <;>
    field_simp [hR,hT] <;> ring

def slopeLikeA (b u z : ℝ) : ℝ := u*(z*gapLikelihoodOdd b u z-b*u*gapLikelihood b u z)
def slopeLikeT (b u z : ℝ) : ℝ :=
  gapLikelihoodOdd b u z+b*u*(z*gapLikelihood b u z-b*u*gapLikelihoodOdd b u z)
def slopeLikeDelta (b w u z : ℝ) : ℝ :=
  let L := gapLikelihood b u z
  gapLikelihoodOdd b u z * (1-w)/(L*gapMix w L)

/-- The fixed-forecast first jet in likelihood coordinates. -/
theorem contactSlope_likelihood_form {b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    let L := gapLikelihood b u z
    let S := gapLikelihoodOdd b u z
    let Δ := slopeLikeDelta b w u z
    realAppendixKernel 1 b b w u z =
      u*phi z*(slopeLikeA b u z*Δ^2 + 2*L*Δ*(u*z*(1-(S/L)^2))) := by
  dsimp only
  rw [gaussian_contactSlope_kernel_factored hu hw]
  unfold slopeLikeDelta slopeLikeA zeroRiskRatio
  obtain ⟨hL,hS⟩ := slopeLike_phase b u z
  rw [hL,hS]
  let r := Real.exp (-(b*u*z))
  let T := Real.exp (b^2*u^2/2)
  let e := 2*r*T
  let N := 1+r^2
  let D := w*N+(1-w)*e
  have hr : 0 < r := Real.exp_pos _
  have he : 0 < e := mul_pos (mul_pos (by norm_num) hr) (Real.exp_pos _)
  have hN : 0 < N := by unfold N; positivity
  have hD : 0 < D := add_pos (mul_pos hw.1 hN) (mul_pos (sub_pos.mpr hw.2) he)
  have hM : gapMix w (N/e) = D/e := by
    unfold gapMix D
    field_simp [he.ne']
    ring
  have hZd : 1+r^2+2*(((1-w)/w)*T)*r = D/w := by
    unfold D e N
    field_simp [hw.1.ne']
    ring
  change 2*u*phi z*((1-w)/w)*((1-r^2)/(1+r^2+2*(((1-w)/w)*T)*r))*
      ((u*z*((1-r^2)/(1+r^2+2*(0:ℝ)*r))-b*u^2)*
        ((1-r^2)/(1+r^2+2*(((1-w)/w)*T)*r))*(((1-w)/w)*T)*r/(1+r^2)
          +4*u*z*r^2/(1+r^2)^2) =
    u*phi z*(u*(z*((1-r^2)/e)-b*u*(N/e))*(((1-r^2)/e)*(1-w)/(N/e*gapMix w (N/e)))^2 +
      2*(N/e)*(((1-r^2)/e)*(1-w)/(N/e*gapMix w (N/e)))*(u*z*(1-(((1-r^2)/e)/(N/e))^2)))
  simp only [mul_zero,zero_mul,add_zero]
  rw [hM,hZd]
  change 2*u*phi z*((1-w)/w)*((1-r^2)/(D/w))*
      ((u*z*((1-r^2)/N)-b*u^2)*((1-r^2)/(D/w))*(((1-w)/w)*T)*r/N+4*u*z*r^2/N^2) = _
  have hDelt : ((1-r^2)/e)*(1-w)/(N/e*(D/e)) =
      (1-w)*(1-r^2)*e/(N*D) := by
    rw [show (N/e)*(D/e) = N*D/e^2 by
      field_simp [he.ne'] <;> ring]
    rw [div_div_eq_mul_div]
    field_simp [he.ne',hN.ne',hD.ne']
    ring
  have hRat : ((1-r^2)/e)/(N/e) = (1-r^2)/N := by
    rw [div_div_eq_mul_div]
    field_simp [he.ne',hN.ne']
  let q := (1-w)*(1-r^2)/D
  let R := (1-r^2)/(D/w)
  let P := (u*z*((1-r^2)/N)-b*u^2)
  let X := 4*u*z*r^2/N^2
  have hq : ((1-w)/w)*R = q := by
    unfold R q
    rw [div_div_eq_mul_div]
    field_simp [hD.ne',hw.1.ne'] <;> ring
  have hrest : R*(((1-w)/w)*T)*r/N = q*(e/N)/2 := by
    calc
      _ = (((1-w)/w)*R)*(T*r)/N := by ring
      _ = _ := by rw [hq]; unfold e; ring
  have ha : u*(z*((1-r^2)/e)-b*u*(N/e)) = (N/e)*P := by
    unfold P
    field_simp [he.ne',hN.ne'] <;> ring
  have hdQ : (1-w)*(1-r^2)*e/(N*D) = q*(e/N) := by
    unfold q
    rw [div_mul_div_comm, mul_comm D N]
  have ht : u*z*(1-((1-r^2)/N)^2) = X := by
    unfold X
    field_simp [hN.ne']
    unfold N
    ring
  have hInv : (N/e)*(e/N) = 1 := by field_simp [hN.ne',he.ne'] <;> ring
  have hInv1 : (N/e)*(q*(e/N)) = q := by
    calc _ = (N/e*(e/N))*q := by ring
         _ = q := by rw [hInv,one_mul]
  have hInv2 : (N/e)*(q*(e/N))^2 = q^2*(e/N) := by
    calc _ = (N/e*(e/N))*(q^2*(e/N)) := by ring
         _ = _ := by rw [hInv,one_mul]
  rw [hDelt,hRat,ha,hdQ,ht]
  change 2*u*phi z*((1-w)/w)*R*(P*R*(((1-w)/w)*T)*r/N+X) =
    u*phi z*((N/e)*P*(q*(e/N))^2+2*(N/e)*(q*(e/N))*X)
  calc
    _ = 2*u*phi z*(((1-w)/w)*R)*(P*(R*(((1-w)/w)*T)*r/N)+X) := by ring
    _ = 2*u*phi z*q*(P*(q*(e/N)/2)+X) := by rw [hq,hrest]
    _ = u*phi z*(P*(q^2*(e/N))+2*q*X) := by ring
    _ = u*phi z*(P*((N/e)*(q*(e/N))^2)+2*((N/e)*(q*(e/N)))*X) := by rw [hInv1,hInv2]
    _ = _ := by ring

#print axioms slopeCorrEntropy_hasDerivAt
#print axioms contactSlope_likelihood_form
end
end MathProofs.SequentialRobustLearning
