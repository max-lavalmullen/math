import MathProofs.WassersteinPhaseSmoothDrift
import MathProofs.WassersteinRegularizedQuotient
import MathProofs.WassersteinNormalizedBumps

/-! Build a globally smooth transport drift with uniformly compact
spatial support, leaving the actual regularized momentum unchanged. -/
open MeasureTheory Set Filter Function
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "Y" => (Fin q → ℝ)
local notation "P" => (ℝ × Y)

theorem phase_product_regularizer_prescribed_drift (ρ : Measure P) [IsFiniteMeasure ρ]
    {v : P → H} (iv : Integrable v ρ)
    {K : Set Y} (hK : IsCompact K) (hρ : ∀ᵐ p ∂ρ, p.2 ∈ K)
    {η : ℝ → ℝ} (ηs : ContDiff ℝ ∞ η) (ηc : HasCompactSupport η) (η0 : ∀ t, 0 ≤ η t)
    {χ : Y → ℝ} (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ) (χ0 : ∀ z, 0 ≤ χ z)
    {S : Set Y} (cS : IsCompact S) (hS : ∀ y ∈ K, ∀ w ∈ tsupport χ, y+w ∈ S)
    {c : Y → ℝ} (cs : ContDiff ℝ ∞ c) (cp : ∀ z ∈ S, 0 < c z)
    {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
      let r (x : P) := (1-δ)*(∫ p, η (x.1-p.1)*χ (x.2-p.2) ∂ρ)+δ*c x.2
      let j (x : P) := (1-δ) • (∫ p, (η (x.1-p.1)*χ (x.2-p.2)) • v p ∂ρ)
      let b (x : P) := (r x)⁻¹ • j x
      ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ b ∧ tsupport b ⊆ univ ×ˢ S ∧
        ∀ x, r x • b x = j x := by
  have sj (t : ℝ) : tsupport
      (fun z ↦ ∫ p, (η (t-p.1) * χ (z-p.2)) • v p ∂ρ) ⊆ S := by
    apply closure_minimal _ cS.isClosed
    intro z hz
    by_contra hn
    apply hz
    rw [← integral_zero P H]
    apply integral_congr_ae
    filter_upwards [hρ] with p hp
    have zero : χ (z-p.2) = 0 := by
      by_contra h
      exact hn (by convert hS p.2 hp (z-p.2) (subset_closure h) using 1; abel)
    rw [zero,mul_zero,zero_smul]
  let d (x : P) := ∫ p, η (x.1-p.1)*χ (x.2-p.2) ∂ρ
  let r (x : P) := (1-δ)*d x+δ*c x.2
  let F (x : P) := ∫ p, (η (x.1-p.1)*χ (x.2-p.2)) • v p ∂ρ
  let j (x : P) := (1-δ) • F x
  have ds : ContDiff ℝ ∞ d := by
    simpa only [d,smul_eq_mul,mul_one] using
      phase_product_regularizer_contDiff ρ (integrable_const (1 : ℝ)) ηs ηc χs χc
  have rs : ContDiff ℝ ∞ r := (contDiff_const.mul ds).add (contDiff_const.mul (cs.comp contDiff_snd))
  have js : ContDiff ℝ ∞ j :=
    (phase_product_regularizer_contDiff ρ iv ηs ηc χs χc).const_smul _
  have rr (x : P) (hx : x ∈ univ ×ˢ S) : 0 < r x := by
    have cd : 0 < c x.2 := cp _ hx.2
    have nd : 0 ≤ d x := integral_nonneg (fun p ↦ mul_nonneg (η0 _) (χ0 _))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr δ1) nd) (mul_pos δ0 cd)
  have jj (x : P) (hx : x ∉ univ ×ˢ S) : j x = 0 := by
    have hz : F x = 0 := by
      by_contra hn
      exact hx ⟨mem_univ _,sj x.1 (subset_closure hn)⟩
    simp [j,hz]
  exact ⟨rs,regularized_quotient_smooth (isClosed_univ.prod cS.isClosed) rs js rr jj⟩

#print axioms phase_product_regularizer_prescribed_drift
end
end WassersteinHarmonicMapUniqueness
