import MathProofs.WassersteinGaussianEntropyFluxIdentity
import MathProofs.WassersteinGaussianPolynomialTail

/-! The actual Gaussian and both derivatives along any target coordinate
share a quadratic-polynomial Gaussian envelope on compact latent support. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def targetGaussianJet1 {q : ℕ} (s : ℝ≥0) (j : Fin q) (y z : HeatCoord q) : ℝ :=
  -(z j-y j)/(2*(s:ℝ))*gaussianHeatDensity s (y,z)

def targetGaussianJet2 {q : ℕ} (s : ℝ≥0) (j : Fin q) (y z : HeatCoord q) : ℝ :=
  gaussianHeatDensity s (y,z)*((z j-y j)^2/(4*(s:ℝ)^2)-1/(2*(s:ℝ)))

theorem gaussianTargetJet_tail {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ (y z : HeatCoord q), heatNormSq y ≤ R → ∀ j : Fin q,
      let M := C*((1+heatNormSq z)*Real.exp (-c*heatNormSq z))
      |gaussianHeatDensity s (y,z)| ≤ M ∧
      |targetGaussianJet1 s j y z| ≤ M ∧ |targetGaussianJet2 s j y z| ≤ M := by
  let t : ℝ := s
  have ht : 0 < t := by exact_mod_cast pos_iff_ne_zero.mpr hs
  let K := heatNormalizingConstant q t*Real.exp (R/(4*t))
  let L₁ := (3+2*R)/(2*t)
  let L₂ := (1+R)/(2*t^2)+1/(2*t)
  let c := 1/(8*t)
  have hK : 0 ≤ K := by dsimp [K,heatNormalizingConstant]; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let C := K*(1+L₁+L₂)
  refine ⟨C,c,by dsimp [C]; positivity,hc,?_⟩
  intro y z hy j M
  let S := heatNormSq z
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp : 0 ≤ 1+S := by positivity
  have dd : (z j-y j)^2 ≤ 2*(S+R) := by
    calc
      _ ≤ ∑ k,(z k-y k)^2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (z k-y k)) (Finset.mem_univ j)
      _ ≤ 2*(S+heatNormSq y) := gaussian_sq_displacement_upper y z
      _ ≤ _ := by linarith
  have d₁ : |z j-y j| ≤ (3+2*R)*(1+S) := by
    have d : |z j-y j| ≤ 1+(z j-y j)^2 := by
      apply abs_le.mpr
      exact ⟨by nlinarith [sq_nonneg (z j-y j+1)],by nlinarith [sq_nonneg (z j-y j-1)]⟩
    exact d.trans (by nlinarith [mul_nonneg hR hS])
  let G := gaussianHeatDensity s (y,z)
  let E := Real.exp (-c*S)
  have hG : 0 ≤ G := gaussianHeatDensity_nonneg _ _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have g : G ≤ K*E := by
    have H := (gaussian_heat_uniform_tail_pointwise (s:=s) ht le_rfl le_rfl y z hy).2
    have e : -(S/2-R)/(4*t) = R/(4*t)+(-c*S) := by dsimp [c]; ring
    change G ≤ heatNormalizingConstant q t*Real.exp (-(S/2-R)/(4*t)) at H
    rwa [e,Real.exp_add,← mul_assoc] at H
  have l₁ : |-(z j-y j)/(2*t)| ≤ L₁*(1+S) := by
    rw [abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
    exact (div_le_div_of_nonneg_right d₁ (by positivity)).trans_eq (by dsimp [L₁]; ring)
  have l₂ : |(z j-y j)^2/(4*t^2)-1/(2*t)| ≤ L₂*(1+S) := by
    have g₁ : (z j-y j)^2/(4*t^2) ≤ (1+R)/(2*t^2)*(1+S) := by
      have d₂ : (z j-y j)^2 ≤ 2*((1+R)*(1+S)) := dd.trans (by nlinarith [mul_nonneg hR hS])
      exact (div_le_div_of_nonneg_right d₂ (by positivity)).trans_eq (by ring)
    have g₂ : 1/(2*t) ≤ (1/(2*t))*(1+S) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have xx := abs_sub_le ((z j-y j)^2/(4*t^2)) 0 (1/(2*t))
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (z j-y j)^2/(4*t^2)),
      abs_of_nonneg (by positivity : 0 ≤ 1/(2*t))] at xx
    exact xx.trans ((add_le_add g₁ g₂).trans_eq (by dsimp [L₂]; ring))
  change |G| ≤ C*((1+S)*E) ∧ |-(z j-y j)/(2*t)*G| ≤ C*((1+S)*E) ∧
    |G*((z j-y j)^2/(4*t^2)-1/(2*t))| ≤ C*((1+S)*E)
  rw [abs_of_nonneg hG,abs_mul,abs_of_nonneg hG,abs_mul,abs_of_nonneg hG]
  have h₀ : 1 ≤ 1+L₁+L₂ := by linarith
  have h₁ : L₁ ≤ 1+L₁+L₂ := by linarith
  have h₂ : L₂ ≤ 1+L₁+L₂ := by linarith
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ K*E := g
      _ ≤ K*((1+S)*E) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hE (by linarith)) hK
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left h₀ hK]) (by positivity)
  · calc
      _ ≤ (L₁*(1+S))*(K*E) := mul_le_mul l₁ g hG (by positivity)
      _ = (K*L₁)*((1+S)*E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hK) (by positivity)
  · calc
      _ ≤ (K*E)*(L₂*(1+S)) := mul_le_mul g l₂ (abs_nonneg _) (by positivity)
      _ = (K*L₂)*((1+S)*E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hK) (by positivity)

#print axioms gaussianTargetJet_tail
end
end WassersteinHarmonicMapUniqueness
