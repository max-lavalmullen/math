import MathProofs.WassersteinBallDistributionLimit

/-! Finite nonlocal scalar energy realizes a genuine local weak gradient.
No pointwise estimate in individual directions is assumed. -/
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem nonlocal_energy_implies_weak_test_bound (hd : 0 < d)
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} (hf : Measurable f) (mf : MemLp f 2 ℒ)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ p, movingDQ Ω f t p ^ 2 ∂(ballDirections d).prod ℒ) ≤ lmtvCd d * A)
    (ψ : localSmoothTests Ω) (v : E) :
    ‖∫ x, f x * fderiv ℝ ψ.val x v‖ ≤ (√A * ‖v‖) * ‖localSmoothTestsLp Ω ψ‖ := by
  let c := lmtvCd d
  let p := localSmoothTestsLp Ω ψ
  have hc : 0 < c := lmtvCd_pos hd
  have mT := ballTensorTest_memLp ψ.property.1.continuous.measurable (localSmoothTests_memLp Ω ψ) v
  let T := mT.toLp _
  have sqT : ‖T‖^2 = ‖p‖^2 * (c * ‖v‖^2) :=
    ballTensorTest_sq_norm ψ.property.1.continuous.measurable (localSmoothTests_memLp Ω ψ) v
  have eqT : ‖T‖ = ‖p‖ * (√c * ‖v‖) := by
    have hq : ‖T‖^2 = (‖p‖ * (√c * ‖v‖))^2 := by
      rw [sqT,mul_pow,mul_pow,Real.sq_sqrt hc.le]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hq
  have hlim := (movingDQ_ball_distribution_limit hΩ hf mf ψ v).norm
  have bound : ‖-c * (∫ x, f x * fderiv ℝ ψ.val x v)‖ ≤ c * (√A * ‖v‖) * ‖p‖ := by
    apply le_of_tendsto hlim
    filter_upwards [h] with t ht
    let m := movingDQ_memLp hΩ hf mf t
    let Q := m.toLp _
    have I : (∫ z, movingDQ Ω f t z * ballTensorTest ψ.val v z ∂(ballDirections d).prod ℒ) =
      inner ℝ Q T := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [m.coeFn_toLp, mT.coeFn_toLp] with z hq hg
      rw [hq,hg,RCLike.inner_apply]
      simp [mul_comm]
    have B : ‖Q‖ ≤ √c * √A := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ √c * √A), mul_pow,
        Real.sq_sqrt hc.le, Real.sq_sqrt hA, realLp_sq_norm]
      exact ht
    rw [I]
    refine (norm_inner_le_norm _ _).trans ?_
    calc
      _ ≤ (√c * √A) * ‖T‖ := mul_le_mul_of_nonneg_right B (norm_nonneg _)
      _ = c * (√A * ‖v‖) * ‖p‖ := by
        rw [eqT]
        calc
          _ = (√c)^2 * (√A * ‖v‖) * ‖p‖ := by ring
          _ = _ := by rw [Real.sq_sqrt hc.le]
  rw [norm_mul,norm_neg,Real.norm_of_nonneg hc.le,mul_assoc] at bound
  exact le_of_mul_le_mul_left bound hc

theorem nonlocal_energy_realizes_weak_gradient (hd : 0 < d)
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} (hf : Measurable f) (mf : MemLp f 2 ℒ)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ p, movingDQ Ω f t p ^ 2 ∂(ballDirections d).prod ℒ) ≤ lmtvCd d * A) :
    ∃ G : E → E, MemLp G 2 ℒ ∧
      ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z) := by
  classical
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have W (i : Fin d) := weak_direction_of_bounded_test Ω mf (e i)
    (by positivity : 0 ≤ √A * ‖e i‖)
    (fun ψ ↦ nonlocal_energy_implies_weak_test_bound hd hΩ hf mf hA h ψ (e i))
  choose g hg1 hg2 using W
  let G : E → E := fun x ↦ ∑ i, g i x • e i
  have mem (i : Fin d) : MemLp (fun x ↦ g i x • e i) 2 ℒ := by
    let L : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight (e i)
    exact (Lp.memLp (g i)).continuousLinearMap_comp L
  refine ⟨G,memLp_finset_sum _ (fun i _ ↦ mem i),?_⟩
  intro z ψ sm cp ct
  let J (i : Fin d) := (∫ x, f x * fderiv ℝ ψ x (e i))
  let K (i : Fin d) := (∫ x, g i x * ψ x)
  let u : localSmoothTests Ω := ⟨ψ,sm,cp,ct⟩
  have eq (i : Fin d) : J i = -K i := hg2 i ψ sm cp ct
  have zdec : ∑ i, z i • e i = z := by
    simpa [e,EuclideanSpace.basisFun_repr] using e.sum_repr z
  have l (x : E) : f x * fderiv ℝ ψ x z = ∑ i, z i * (f x * fderiv ℝ ψ x (e i)) := by
    conv_lhs => rw [← zdec]
    rw [_root_.map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    ring
  have r (x : E) : directionGrad G z x * ψ x = ∑ i, z i * (g i x * ψ x) := by
    simp only [directionGrad,G,sum_inner,real_inner_smul_left,EuclideanSpace.basisFun_inner,e,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have iJ (i : Fin d) : Integrable (fun x ↦ z i * (f x * fderiv ℝ ψ x (e i))) ℒ :=
    (real_memLp_mul_integrable mf (localSmoothTests_fderiv_memLp Ω (e i) u)).const_mul _
  have iK (i : Fin d) : Integrable (fun x ↦ z i * (g i x * ψ x)) ℒ :=
    (real_memLp_mul_integrable (Lp.memLp (g i)) (localSmoothTests_memLp Ω u)).const_mul _
  simp_rw [l,r,integral_finset_sum _ (fun i _ ↦ iJ i),
    integral_finset_sum _ (fun i _ ↦ iK i),integral_const_mul]
  change ∑ i, z i * J i = -(∑ i, z i * K i)
  simp_rw [eq,mul_neg,Finset.sum_neg_distrib]

#print axioms nonlocal_energy_implies_weak_test_bound
#print axioms nonlocal_energy_realizes_weak_gradient
end
end WassersteinHarmonicMapUniqueness
