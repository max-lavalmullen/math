import MathProofs.PersuasionNormalizedFacetFit
import MathProofs.PersuasionContractionVolume
import MathProofs.PersuasionStrictCertificate

/-! Match the three distinct horizon scales (bisection, inset, and
coverage). A fixed error constant and a fixed strict seed margin yield
eventual inward feasibility and eventually enough covered volume. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory
open scoped BigOperators
noncomputable section

def horizonRatio (T : ℕ) : ℝ := ((T+1:ℕ):ℝ)⁻¹

theorem horizonRatio_positive (T : ℕ) : 0 < horizonRatio T := by unfold horizonRatio; positivity

theorem horizonRatio_le_one (T : ℕ) : horizonRatio T≤1 := by
  unfold horizonRatio
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero T))

theorem horizonRatio_mul_next (T k : ℕ) :
    ((T+1:ℕ):ℝ)*(horizonRatio T)^(k+1)=(horizonRatio T)^k := by
  rw [pow_succ,mul_comm ((T+1:ℕ):ℝ),mul_assoc]
  unfold horizonRatio
  rw [inv_mul_cancel₀ (by positivity : (((T+1:ℕ):ℝ))≠0),mul_one]

theorem horizonRatio_pow_succ_le (T k : ℕ) : horizonRatio T^(k+1) ≤ horizonRatio T^k := by
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (horizonRatio_positive T).le _) (horizonRatio_le_one T)

theorem fit_error_below_inset (T d : ℕ) (C : ℝ) (h : C<((T+1:ℕ):ℝ)) :
    C*horizonRatio T^(d+3)<horizonRatio T^(d+2) := by
  have H := mul_lt_mul_of_pos_right h (pow_pos (horizonRatio_positive T) (d+3))
  rwa [show d+3=(d+2)+1 by omega,horizonRatio_mul_next] at H

theorem contract_at_horizon_scale (T k : ℕ) (C : ℝ) (hC : 0≤C)
    (hT : C≤((T+1:ℕ):ℝ)) :
    C*horizonRatio T^(k+1) ∈ Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg hC (pow_nonneg (horizonRatio_positive T).le _),?_⟩
  rw [pow_succ]
  calc
    _ = horizonRatio T^k*(C*horizonRatio T) := by ring
    _ ≤ horizonRatio T^k*1 := mul_le_mul_of_nonneg_left ?_ (pow_nonneg (horizonRatio_positive T).le _)
    _ ≤ 1 := by rw [mul_one]; exact pow_le_one₀ (horizonRatio_positive T).le (horizonRatio_le_one T)
  rw [horizonRatio,← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr hT

theorem candidate_inward_fit_at_horizon {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (hD : Convex ℝ D) (g g' : F → E →L[ℝ] ℝ) (b b' : F → ℝ)
    (seed : E) (hseed : seed∈D) (d T : ℕ) (C m : ℝ)
    (hC : 0≤C) (hm : 0<m) (hT : C<((T+1:ℕ):ℝ)) (hT' : (1+C)/m≤((T+1:ℕ):ℝ))
    (hmargin : ∀ j, m≤affineScore (g j) (b j) seed)
    (herr : ∀ x∈D, ∀ j, |affineScore (g' j) (b' j) x-affineScore (g j) (b j) x|≤
      C*horizonRatio T^(d+3)) :
    let δ := horizonRatio T^(d+2)
    let θ := ((1+C)/m)*δ
    let trueCell := facetPolytope D g b 0
    let candidate := facetPolytope D g' b' δ
    (∀ x∈candidate, ∀ j, 0<affineScore (g j) (b j) x) ∧
      contractToward trueCell seed θ⊆candidate := by
  dsimp only
  let δ := horizonRatio T^(d+2)
  let θ := ((1+C)/m)*δ
  have hθ : θ∈Icc (0:ℝ) 1 :=
    contract_at_horizon_scale T (d+1) ((1+C)/m) (by positivity) hT'
  have H : δ+C*horizonRatio T^(d+3)≤θ*m := by
    have he : θ*m=(1+C)*δ := by dsimp [θ]; field_simp [hm.ne']
    have hg := mul_le_mul_of_nonneg_left (horizonRatio_pow_succ_le T (d+2)) hC
    rw [he]
    change δ+C*horizonRatio T^((d+2)+1)≤(1+C)*δ
    linarith
  obtain ⟨ha,hb⟩ := facet_fit_strict_and_contract D hD g g' b b' seed hseed hθ.1 hθ.2
    (fit_error_below_inset T d C hT) hmargin herr H
  refine ⟨ha,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hb x hx

theorem contraction_loss_scale_suffices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (X : Set E) (C : ℝ) (T : ℕ)
    (h : (Module.finrank ℝ E:ℝ)*C*μ.real X≤((T+1:ℕ):ℝ)) :
    (Module.finrank ℝ E:ℝ)*(C*horizonRatio T^(Module.finrank ℝ E+2))*μ.real X ≤
      horizonRatio T^(Module.finrank ℝ E+1) := by
  have H := mul_le_mul_of_nonneg_right h
    (pow_nonneg (horizonRatio_positive T).le (Module.finrank ℝ E+2))
  rw [show Module.finrank ℝ E+2=(Module.finrank ℝ E+1)+1 by omega,horizonRatio_mul_next] at H
  nlinarith only [H]

#print axioms fit_error_below_inset
#print axioms candidate_inward_fit_at_horizon
#print axioms contraction_loss_scale_suffices

end
end JointPriorBiasPersuasion
