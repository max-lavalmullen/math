import MathProofs.SequentialGaussianAppendixFormula
import MathProofs.SequentialGaussianTailCertificate

/-! Certified observation-domain truncation for the analytic integrands:
the omitted part of each actual risk jet is less than 2e-12. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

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

private theorem lossJets_bound_core {u a z d Y E : ℝ}
    (hY : 1 ≤ Y) (hE : 0 ≤ E) (hK : |u*z| ≤ Y)
    (hd : d ∈ Icc (-(1:ℝ)/2) (1/2))
    (H₀ : |observationJet₀ u a z| ≤ 2*E)
    (H₁ : |observationJet₁ u a z| ≤ 2*Y*E)
    (H₂ : |observationJet₂ u a z| ≤ 2*Y^2*E) :
    |lossJet₀ u a z d| ≤ 18*Y^2*E ∧
    |lossJet₁ u a z d| ≤ 18*Y^2*E ∧
    |lossJet₂ u a z d| ≤ 18*Y^2*E := by
  let D := oracleJet₀ (u*z) a-d
  let P := oracleJet₁ (u*z) a
  let Q := oracleJet₂ (u*z) a
  have hY₀ := zero_le_one.trans hY
  have hD : |D| ≤ 1 := by
    have H := oracleJet₀_half (u*z) a
    rw [abs_le]
    constructor <;> dsimp [D] <;> linarith [H.1,H.2,hd.1,hd.2]
  have hD2 : D^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg D) hD 2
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
  have hYsq : 1 ≤ Y^2 := by simpa using pow_le_pow_left₀ zero_le_one hY 2
  have hYle : Y ≤ Y^2 := by nlinarith only [mul_nonneg hY₀ (sub_nonneg.mpr hY)]
  refine ⟨K₀.trans ?_, K₁.trans ?_, K₂⟩
  all_goals apply mul_le_mul_of_nonneg_right _ hE <;> linarith

theorem appendix_jet_tail_pointwise (i : Fin 3) {a b w u z : ℝ}
    (ha : |a| ≤ (11:ℝ)/2) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) (hz : 14 ≤ z) :
    |2*u*positiveLossJet i a b w u z| ≤ 40*(z+11/2)^2*phi (z-11/2) := by
  let E := phi (z-11/2)
  let Y := z+11/2
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hY₀ := zero_le_one.trans hY
  have hE : 0 ≤ E := (phi_pos _).le
  have hK : |u*z| ≤ Y := by
    rw [abs_of_nonneg (mul_nonneg hu.1 (by linarith))]
    have h := mul_le_mul_of_nonneg_right hu.2 (show 0 ≤ z by linarith)
    dsimp [Y]
    linarith only [h]
  have hq (q : ℝ) (h : |q| ≤ 1) : |q*a| ≤ (11:ℝ)/2 := by
    rw [abs_mul]
    simpa using (mul_le_mul_of_nonneg_right h (abs_nonneg a)).trans (by simpa using ha)
  have H (q : ℝ) (hq0 : |q| ≤ 1) :
      |shiftedPhi q a z| ≤ E ∧
      |shiftedPhi₁ q a z| ≤ Y*E ∧
      |shiftedPhi₂ q a z| ≤ Y^2*E := by
    have hb := abs_le.mp (hq q hq0)
    have hl : z-11/2 ≤ z-q*a := by linarith only [hb.2]
    have hpos : 0 ≤ z-q*a := (by linarith : 0 ≤ z-11/2).trans hl
    have hr : z-q*a ≤ Y := by dsimp [Y]; linarith only [hb.1]
    have hp : |shiftedPhi q a z| ≤ E := by
      rw [shiftedPhi,abs_of_nonneg (phi_pos _).le]
      dsimp [E]
      unfold phi
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply Real.exp_le_exp.mpr
      have h := pow_le_pow_left₀ (show 0 ≤ z-11/2 by linarith) hl 2
      linarith only [h]
    refine ⟨hp,?_,?_⟩
    · rw [shiftedPhi₁,abs_mul,abs_mul,abs_of_nonneg hpos]
      refine mul_le_mul ?_ hp (abs_nonneg _) hY₀ 
      simpa using ((mul_le_mul_of_nonneg_right hq0 hpos).trans (by simpa using hr))
    · rw [shiftedPhi₂,abs_mul,abs_mul,abs_pow]
      have h2 : |q|^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg q) hq0 2
      have hR : |(z-q*a)^2-1| ≤ Y^2 := by
        have h := pow_le_pow_left₀ hpos hr 2
        have h' : 1 ≤ Y^2 := by simpa using pow_le_pow_left₀ zero_le_one hY 2
        rw [abs_le]
        constructor <;> linarith [sq_nonneg (z-q*a)]
      refine mul_le_mul ?_ hp (abs_nonneg _) (sq_nonneg _)
      simpa using (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans (by simpa using hR)
  obtain ⟨p₀,p₁,p₂⟩ := H u (by simpa [abs_of_nonneg hu.1] using hu.2)
  obtain ⟨n₀,n₁,n₂⟩ := H (-u) (by simpa [abs_of_nonneg hu.1] using hu.2)
  have H₀ : |observationJet₀ u a z| ≤ 2*E :=
    (abs_add_le ..).trans (by linarith only [p₀,n₀])
  have H₁ : |observationJet₁ u a z| ≤ 2*Y*E := by
    unfold observationJet₁
    exact (abs_add_le ..).trans (by linarith only [p₁,n₁])
  have H₂ : |observationJet₂ u a z| ≤ 2*Y^2*E := by
    unfold observationJet₂
    exact (abs_add_le ..).trans (by linarith only [p₂,n₂])
  have h : |positiveLossJet i a b w u z| ≤ 18*Y^2*E := by
    obtain ⟨h₀,h₁,h₂⟩ := lossJets_bound_core hY hE hK (saddleForecast_bounded b w (u^2) z hw) H₀ H₁ H₂
    unfold positiveLossJet
    split_ifs <;> assumption
  change |2*u*positiveLossJet i a b w u z| ≤ 40*Y^2*E
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hu.1)]
  have h0 := mul_le_mul (show 2*u ≤ 2 by linarith [hu.2]) h (abs_nonneg _) (by norm_num : 0 ≤ (2:ℝ))
  exact h0.trans (by nlinarith only [mul_nonneg (sq_nonneg Y) hE])

#print axioms appendix_jet_tail_pointwise
end
end MathProofs.SequentialRobustLearning
