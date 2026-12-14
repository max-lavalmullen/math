import MathProofs.WassersteinBalancedLineLaws

/-! Pass from the balanced real density to its measure and give a single
compact state support, independent of all intermediate times. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1200000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem phase_balanced_density_nonneg (ρ : Measure P)
    {η : ℝ → ℝ} {χ c : Y → ℝ} (η0 : ∀ t, 0 ≤ η t) (χ0 : ∀ z, 0 ≤ χ z)
    (c0 : ∀ z, 0 ≤ c z) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (x : P) :
    0 ≤ phaseBalancedDensity ρ η χ c δ x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr δ1)
    (integral_nonneg fun _ ↦ mul_nonneg (η0 _) (χ0 _))) (mul_nonneg δ0 (c0 _))

theorem phase_balanced_density_compact (ρ : Measure P)
    {K : Set Y} (cK : IsCompact K) (sK : ∀ᵐ p ∂ρ, p.2 ∈ K)
    (η : ℝ → ℝ) {χ c : Y → ℝ} (χc : HasCompactSupport χ) (cc : HasCompactSupport c)
    (δ : ℝ) :
    ∃ S : Set Y, IsCompact S ∧
      ∀ t, tsupport (fun z ↦ phaseBalancedDensity ρ η χ c δ (t,z)) ⊆ S := by
  obtain ⟨S,cS,hS⟩ := phase_product_regularizer_support (v:=fun _ ↦ (1 : ℝ)) ρ cK sK η χc
  have b (t : ℝ) : tsupport (fun z ↦ phaseProductDensity ρ η χ (t,z)) ⊆ S := by
    simpa only [phaseProductDensity, smul_eq_mul,mul_one] using hS t
  refine ⟨S ∪ tsupport c,cS.union cc,fun t ↦ closure_minimal ?_ (cS.isClosed.union cc.isClosed)⟩
  intro z hz
  by_contra hn
  have B : phaseProductDensity ρ η χ (t,z) = 0 := by
    by_contra hh
    exact hn (Or.inl (b t (subset_closure hh)))
  have C : c z = 0 := by
    by_contra hh
    exact hn (Or.inr (subset_closure hh))
  exact hz (by simp [phaseBalancedDensity,B,C])

theorem phase_balanced_law_compact_support (ρ : Measure P)
    {K : Set Y} (cK : IsCompact K) (sK : ∀ᵐ p ∂ρ, p.2 ∈ K)
    (η : ℝ → ℝ) {χ c : Y → ℝ} (χc : HasCompactSupport χ) (cc : HasCompactSupport c)
    (δ : ℝ) :
    ∃ S : Set Y, IsCompact S ∧ ∀ t,
      (volume.withDensity (fun z ↦ ENNReal.ofReal (phaseBalancedDensity ρ η χ c δ (t,z)))) Sᶜ = 0 := by
  obtain ⟨S,cS,hS⟩ := phase_balanced_density_compact ρ cK sK η χc cc δ
  refine ⟨S,cS,?_⟩
  intro t
  rw [withDensity_apply _ cS.measurableSet.compl,← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem cS.measurableSet.compl] with z hz
  have H0 : phaseBalancedDensity ρ η χ c δ (t,z) = 0 := by
    by_contra h
    exact hz (hS t (subset_closure h))
  simp [H0]

theorem density_weak_identity_as_measure {r : P → ℝ}
    (mr : Measurable r) (pr : ∀ x, 0 ≤ r x)
    {V : P → Y} {t : ℝ} {f : Y → ℝ}
    (h : HasDerivAt (fun u ↦ ∫ z, f z * r (u,z) ∂volume)
      (∫ z, r (t,z)*fderiv ℝ f z (V (t,z)) ∂volume) t) :
    let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
    HasDerivAt (fun u ↦ ∫ z, f z ∂μ u)
      (∫ z, fderiv ℝ f z (V (t,z)) ∂μ t) t := by
  intro μ
  have hf (u : ℝ) (F : Y → ℝ) :
      (∫ z, F z ∂μ u) = ∫ z, r (u,z)*F z ∂volume := by
    have m : Measurable (fun z ↦ ENNReal.ofReal (r (u,z))) :=
      (mr.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [show μ u = _ from rfl, integral_withDensity_eq_integral_toReal_smul m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (pr _), smul_eq_mul]
  have e : (fun u ↦ ∫ z, f z ∂μ u) = (fun u ↦ ∫ z, f z * r (u,z) ∂volume) := by
    funext u
    simpa only [mul_comm] using hf u f
  rw [e,hf]
  exact h

#print axioms phase_balanced_density_nonneg
#print axioms phase_balanced_density_compact
#print axioms phase_balanced_law_compact_support
#print axioms density_weak_identity_as_measure
end
end WassersteinHarmonicMapUniqueness
