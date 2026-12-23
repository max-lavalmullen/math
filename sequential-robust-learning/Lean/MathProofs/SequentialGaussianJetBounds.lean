import MathProofs.SequentialGaussianRiskJets
import MathProofs.SequentialFairUniformIntegrability

/-! Integrable strength-jet envelope, uniform over all dates and compact
evaluation-strength ranges. It makes both differentiations legitimate. -/
open scoped Topology
open Set Filter MeasureTheory ProbabilityTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def gaussianJetEnvelope (A z : ℝ) : ℝ :=
  20*Real.exp (2*(1+A)) * (phi z * Real.exp ((A+2)*|z|))

private theorem exp_abs_density_integrable (B : ℝ) (hB : 0 ≤ B) :
    Integrable (fun z ↦ phi z * Real.exp (B*|z|)) := by
  have hi := expEnvelope_integrable gaussianReal_exponentialBound
    (f := fun z : ℝ ↦ Real.exp (B*|z|)) (by fun_prop) hB (C := 1) (by norm_num)
    (fun z ↦ by simp [abs_of_nonneg (Real.exp_nonneg _)])
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hi
  have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (Eventually.of_forall fun z ↦ gaussianPDF_lt_top)).mp hi
  simpa only [phi_eq_unitPDF,toReal_gaussianPDF,smul_eq_mul] using h

theorem gaussianJetEnvelope_integrable {A : ℝ} (hA : 0 ≤ A) :
    Integrable (gaussianJetEnvelope A) :=
  (exp_abs_density_integrable (A+2) (by linarith)).const_mul _

private theorem shiftedPhi_bound {q a A z : ℝ} (hq : |q| ≤ 1) (ha : |a| ≤ A) :
    |shiftedPhi q a z| ≤ phi z * Real.exp (A*|z|) := by
  have hA := (abs_nonneg a).trans ha
  have hqa : |q*a| ≤ A := by rw [abs_mul]; simpa using (mul_le_mul_of_nonneg_right hq (abs_nonneg a)).trans (by simpa using ha)
  have hqaz : |q*a*z| ≤ A*|z| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hqa (abs_nonneg z)
  have hE : -(q*a)^2/2+(q*a)*z ≤ A*|z| := by
    linarith only [hqaz,le_abs_self (q*a*z),sq_nonneg (q*a)]
  rw [shiftedPhi,abs_of_nonneg (phi_pos _).le,gauss_shift_factor, mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (phi_pos _).le

private theorem abs_shift_le {q a A z : ℝ} (hq : |q| ≤ 1) (ha : |a| ≤ A) :
    |z-q*a| ≤ |z|+A := by
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul]
  simpa using (mul_le_mul_of_nonneg_right hq (abs_nonneg a)).trans (by simpa using ha)

private theorem shiftedPhi₁_bound {q a A z : ℝ} (hq : |q| ≤ 1) (ha : |a| ≤ A) :
    |shiftedPhi₁ q a z| ≤ (1+A+|z|)*(phi z * Real.exp (A*|z|)) := by
  rw [shiftedPhi₁,abs_mul,abs_mul]
  apply mul_le_mul _ (shiftedPhi_bound hq ha) (abs_nonneg _)
    (show 0 ≤ 1+A+|z| by linarith only [abs_nonneg z,(abs_nonneg a).trans ha])
  calc
    _ ≤ 1*|z-q*a| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    _ ≤ _ := by linarith [abs_shift_le (z := z) hq ha]

private theorem shiftedPhi₂_bound {q a A z : ℝ} (hq : |q| ≤ 1) (ha : |a| ≤ A) :
    |shiftedPhi₂ q a z| ≤ (1+A+|z|)^2*(phi z * Real.exp (A*|z|)) := by
  have hN : 0 ≤ |z|+A := add_nonneg (abs_nonneg _) ((abs_nonneg a).trans ha)
  have hQ : |q|^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg q) hq 2
  have hX := pow_le_pow_left₀ (abs_nonneg (z-q*a)) (abs_shift_le (z := z) hq ha) 2
  rw [sq_abs] at hX
  have h : |(z-q*a)^2-1| ≤ (1+A+|z|)^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _),abs_one]
    nlinarith only [hX,hN]
  rw [shiftedPhi₂,abs_mul,abs_mul,abs_pow]
  apply mul_le_mul _ (shiftedPhi_bound hq ha) (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_right hQ (abs_nonneg _)).trans (by simpa using h)

private theorem oracleJet₀_half (k a : ℝ) : oracleJet₀ k a ∈ Icc (-(1:ℝ)/2) (1/2) := by
  simpa [gaussianOracle,oracleJet₀] using gaussianOracle_bounded (k*a) 1 1

private theorem oracleJet₁_bound (k a : ℝ) : |oracleJet₁ k a| ≤ |k| := by
  have h := Real.one_le_cosh (k*a)
  have hD : 1 ≤ 2*Real.cosh (k*a)^2 := by nlinarith only [h,sq_nonneg (Real.cosh (k*a)-1)]
  rw [oracleJet₁,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*Real.cosh (k*a)^2)]
  exact div_le_self (abs_nonneg _) hD

private theorem oracleJet₂_bound (k a : ℝ) : |oracleJet₂ k a| ≤ |k|^2 := by
  have h : |Real.tanh (k*a)| ≤ 1 := by
    have H := oracleJet₀_half k a
    rw [abs_le]
    have h1 := H.1
    have h2 := H.2
    unfold oracleJet₀ at h1 h2
    exact ⟨by linarith [h1],by linarith [h2]⟩
  have hD : 1 ≤ Real.cosh (k*a)^2 := by
    simpa using pow_le_pow_left₀ zero_le_one (Real.one_le_cosh (k*a)) 2
  rw [oracleJet₂,abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (Real.cosh (k*a))),abs_pow]
  exact (div_le_self (by positivity) hD).trans (by simpa using mul_le_mul_of_nonneg_left h (sq_nonneg |k|))

set_option maxHeartbeats 1000000 in
theorem lossJets_bound {u a z d A : ℝ} (hu : |u| ≤ 1) (ha : |a| ≤ A)
    (hd : d ∈ Icc (-(1:ℝ)/2) (1/2)) :
    |lossJet₀ u a z d| ≤ gaussianJetEnvelope A z ∧
    |lossJet₁ u a z d| ≤ gaussianJetEnvelope A z ∧
    |lossJet₂ u a z d| ≤ gaussianJetEnvelope A z := by
  let E := phi z * Real.exp (A*|z|)
  let Y := 1+A+|z|
  let D := oracleJet₀ (u*z) a-d
  let P := oracleJet₁ (u*z) a
  let Q := oracleJet₂ (u*z) a
  have hA := (abs_nonneg a).trans ha
  have hE : 0 ≤ E := mul_nonneg (phi_pos _).le (Real.exp_nonneg _)
  have hY : 1 ≤ Y := by dsimp [Y]; linarith [abs_nonneg z]
  have hY₀ := zero_le_one.trans hY
  have hn : |-u| ≤ 1 := by simpa using hu
  have H₀ : |observationJet₀ u a z| ≤ 2*E := by
    unfold observationJet₀
    exact (abs_add_le ..).trans (by linarith only [shiftedPhi_bound (z := z) hu ha,shiftedPhi_bound (z := z) hn ha])
  have H₁ : |observationJet₁ u a z| ≤ 2*Y*E := by
    unfold observationJet₁
    exact (abs_add_le ..).trans (by linarith only [shiftedPhi₁_bound (z := z) hu ha,shiftedPhi₁_bound (z := z) hn ha])
  have H₂ : |observationJet₂ u a z| ≤ 2*Y^2*E := by
    unfold observationJet₂
    exact (abs_add_le ..).trans (by linarith only [shiftedPhi₂_bound (z := z) hu ha,shiftedPhi₂_bound (z := z) hn ha])
  have hD : |D| ≤ 1 := by
    have H := oracleJet₀_half (u*z) a
    rw [abs_le]
    constructor <;> dsimp [D] <;> linarith [H.1,H.2,hd.1,hd.2]
  have hD2 : D^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg D) hD 2
  have hK : |u*z| ≤ Y := by
    rw [abs_mul]
    exact (by simpa using mul_le_mul_of_nonneg_right hu (abs_nonneg z) : |u| *|z| ≤ |z|).trans
      (by dsimp [Y]; linarith)
  have hP : |P| ≤ Y := (oracleJet₁_bound _ _).trans hK
  have hP2 : P^2 ≤ Y^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg P) hP 2
  have hQ : |Q| ≤ Y^2 := (oracleJet₂_bound _ _).trans (pow_le_pow_left₀ (abs_nonneg _) hK 2)
  have K₀ : |lossJet₀ u a z d| ≤ 2*E := by
    change |observationJet₀ u a z * D^2| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg D)]
    simpa using mul_le_mul H₀ hD2 (sq_nonneg _) (by positivity : 0 ≤ 2*E)
  have K₁ : |lossJet₁ u a z d| ≤ 6*Y*E := by
    change |observationJet₁ u a z * D^2 + 2*observationJet₀ u a z*D*P| ≤ _
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg D),abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    have h1 : |observationJet₁ u a z| *D^2 ≤ 2*Y*E := by
      simpa using mul_le_mul H₁ hD2 (sq_nonneg _) (by positivity : 0 ≤ 2*Y*E)
    have h2 : 2*|observationJet₀ u a z| *|D| *|P| ≤ 2*(2*E)*1*Y := by gcongr
    linarith only [h1,h2]
  have K₂ : |lossJet₂ u a z d| ≤ 18*Y^2*E := by
    change |observationJet₂ u a z*D^2 + 4*observationJet₁ u a z*D*P +
      2*observationJet₀ u a z*(P^2+D*Q)| ≤ _
    refine ((abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg D),abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ)),
      abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    have h1 : |observationJet₂ u a z| *D^2 ≤ 2*Y^2*E := by
      simpa using mul_le_mul H₂ hD2 (sq_nonneg _) (by positivity : 0 ≤ 2*Y^2*E)
    have h2 : 4*|observationJet₁ u a z| *|D| *|P| ≤ 4*(2*Y*E)*1*Y := by gcongr
    have h3 : |P^2+D*Q| ≤ Y^2+1*Y^2 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_of_nonneg (sq_nonneg P),abs_mul]
      gcongr
    have h4 : 2*|observationJet₀ u a z| *|P^2+D*Q| ≤ 2*(2*E)*(Y^2+1*Y^2) := by gcongr
    linarith only [h1,h2,h4]
  have hY2 : Y^2 ≤ Real.exp (2*Y) := by
    rw [show 2*Y = Y+Y by ring,Real.exp_add,←pow_two]
    exact pow_le_pow_left₀ hY₀ (by linarith [Real.add_one_le_exp Y]) 2
  have hEnd : 20*Y^2*E ≤ gaussianJetEnvelope A z := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY2 hE) (by norm_num : 0 ≤ (20:ℝ))
    unfold gaussianJetEnvelope
    dsimp [Y,E] at hh
    rw [show 2*(1+A+|z|) = 2*(1+A)+2*|z| by ring,Real.exp_add] at hh
    rw [show (A+2)*|z| = A*|z|+2*|z| by ring,Real.exp_add]
    convert hh using 1 <;> dsimp [Y,E] <;> ring
  have hYsq : 1 ≤ Y^2 := by simpa using pow_le_pow_left₀ zero_le_one hY 2
  have hYle : Y ≤ Y^2 := by nlinarith only [mul_nonneg hY₀ (sub_nonneg.mpr hY)]
  refine ⟨K₀.trans (?_ : 2*E ≤ 20*Y^2*E) |>.trans hEnd,
    K₁.trans (?_ : 6*Y*E ≤ 20*Y^2*E) |>.trans hEnd,
    K₂.trans (?_ : 18*Y^2*E ≤ 20*Y^2*E) |>.trans hEnd⟩
  all_goals apply mul_le_mul_of_nonneg_right _ hE <;> linarith

#print axioms gaussianJetEnvelope_integrable
#print axioms lossJets_bound
end
end MathProofs.SequentialRobustLearning
