import MathProofs.SequentialFiniteAveragedJets
import MathProofs.SequentialFiniteCoefficientEnvelope
import MathProofs.SequentialJetPolynomialEnvelope
import MathProofs.SequentialFairUniformIntegrability

/-! Absolute uniform bounds for actual finite-risk second and third derivatives.
Sub-Gaussian count moments absorb trial-local polynomial factors. -/
open Set
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1400000

theorem localRiskIntegrand₂₃_bound {T t : ℕ} {a A z d : ℝ}
    (hT : 0 < T) (hTa : 2*A^2 ≤ (T:ℝ)) (ht : t ≤ T)
    (ha : a ∈ Icc 0 A) (hd : |d| ≤ 1/2) :
    let M := 64*(1+A)
    |localRiskIntegrand₂ T t a z d| ≤ 88*M^3*Real.exp ((M+3)*|z|) ∧
      |localRiskIntegrand₃ T t a z d| ≤ 88*M^3*Real.exp ((M+3)*|z|) := by
  let M := 64*(1+A)
  let B := M*(1+|z|)
  have hA := ha.1.trans ha.2
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hA]
  have hMp := zero_le_one.trans hM
  have hMB : M ≤ B := by
    dsimp only [B]
    exact le_mul_of_one_le_right hMp (by linarith only [abs_nonneg z])
  have hB : 1 ≤ B := hM.trans hMB
  have hBpow : B^2 ≤ B^3 := by
    rw [pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (sq_nonneg B)
  rcases finiteCoefficient_envelope hT hTa ht ha with ⟨hα,hβ,hα₁,hα₂,hα₃,hβ₁,hβ₂,hβ₃⟩
  have hR {b : ℝ} (hb : |b| ≤ M) : |b*z| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (by
      dsimp [B]
      nlinarith only [hMp,abs_nonneg z])
  have hG : |localLogTilt T t a*z| ≤ M*|z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hβ (abs_nonneg _)
  have h₂ := expHypJet₂_envelope hB hα hd (hα₁.trans hMB) (hα₂.trans hMB) (hR hβ₁) (hR hβ₂)
    (K := localLogTilt T t a*z)
  have h₃ := expHypJet₃_envelope hB hα hd (hα₁.trans hMB) (hα₂.trans hMB) (hα₃.trans hMB)
    (hR hβ₁) (hR hβ₂) (hR hβ₃) (K := localLogTilt T t a*z)
  have hPad : 24*B^2 ≤ 88*B^3 := by nlinarith only [hBpow,sq_nonneg B]
  have hGrowth : 88*B^3*Real.exp |localLogTilt T t a*z| ≤ 88*M^3*Real.exp ((M+3)*|z|) := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hG) (by positivity : 0 ≤ 88*B^3)).trans ?_
    have h := polynomialExp_growth_to_exp (f := fun z ↦ 88*M^3*(1+|z|)^3*Real.exp (M*|z|))
      (by positivity : (0:ℝ) ≤ 88*M^3) 3 (fun z ↦ by
        rw [abs_of_nonneg (by positivity)])
    have hz := h z
    rw [abs_of_nonneg (by positivity)] at hz
    convert hz using 1
    · unfold B
      ring
  exact ⟨h₂.trans ((mul_le_mul_of_nonneg_right hPad (Real.exp_nonneg _)).trans hGrowth),h₃.trans hGrowth⟩

theorem averageFairRisk_exp_bound {F : ℕ → ℝ → ℝ → ℝ} {T : ℕ} {d : ℕ → ℕ → ℝ}
    {C r : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : ∀ t ∈ Finset.Icc 1 T, ∀ k ∈ Finset.range (t+1),
      |F t (normalizedCount t k) (d t k)| ≤ C*Real.exp (r*|normalizedCount t k|)) :
    |averageFairRisk F T d| ≤ C*(2*Real.exp (r^2/2)) := by
  have ht₀ : (0:ℝ) < T := by exact_mod_cast hT
  have H (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :
      |∑ k ∈ Finset.range (t+1), fairCount t k * F t (normalizedCount t k) (d t k)| ≤
        C*(2*Real.exp (r^2/2)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range (t+1), C*(fairCount t k*Real.exp (r*|normalizedCount t k|)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_of_nonneg (fairCount_nonneg t k),show C*(fairCount t k*Real.exp (r*|normalizedCount t k|)) =
          fairCount t k*(C*Real.exp (r*|normalizedCount t k|)) by ring]
        exact mul_le_mul_of_nonneg_left (h t ht k hk) (fairCount_nonneg t k)
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (fairCount_exp_abs_le t hr) hC
  unfold averageFairRisk
  rw [abs_div,abs_of_pos ht₀]
  apply (div_le_iff₀ ht₀).2
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum H).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
  norm_num
  ring

theorem finiteRisk_uniform_jet₂₃_bound {T : ℕ} {d : ℕ → ℕ → ℝ} {a A : ℝ}
    (hT : 0 < T) (hTa : 2*A^2 ≤ (T:ℝ)) (ha : a ∈ Icc 0 A)
    (hd : CountForecastAdmissible d) :
    let M := 64*(1+A)
    let C := 88*M^3*(2*Real.exp ((M+3)^2/2))
    |averageFairRisk (fun t z p ↦ localRiskIntegrand₂ T t a z p) T d| ≤ C ∧
      |averageFairRisk (fun t z p ↦ localRiskIntegrand₃ T t a z p) T d| ≤ C := by
  let M := 64*(1+A)
  have hA := ha.1.trans ha.2
  have hMp : 0 ≤ M := by positivity
  have hCp : 0 ≤ 88*M^3 := by positivity
  have hR : 0 ≤ M+3 := by positivity
  constructor
  · apply averageFairRisk_exp_bound hT hCp hR
    intro t ht k _
    exact (localRiskIntegrand₂₃_bound hT hTa (Finset.mem_Icc.mp ht).2 ha (abs_le.mpr (by simpa only [neg_div] using hd t k))).1
  · apply averageFairRisk_exp_bound hT hCp hR
    intro t ht k _
    exact (localRiskIntegrand₂₃_bound hT hTa (Finset.mem_Icc.mp ht).2 ha (abs_le.mpr (by simpa only [neg_div] using hd t k))).2

#print axioms finiteRisk_uniform_jet₂₃_bound
end
end MathProofs.SequentialRobustLearning
