import MathProofs.WassersteinFundamentalWeakDerivative

/-! Exact -ΔΦ = c δ in the usual test-function formulation. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1300000 in
theorem sourceFundamentalPotential_dirac_distribution_at_zero (hd : 2 ≤ d)
    {ψ : E → ℝ} (sm : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ) :
    (∫ x : E, sourceFundamentalPotential 0 x * Δ ψ x ∂ℒ) =
      -(fundamentalFluxConstant d*ψ 0) := by
  let Φ := sourceFundamentalPotential (0:E)
  let G := gradient Φ
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let η (i : Fin d) := fun x : E ↦ fderiv ℝ ψ x (e i)
  have hs (i : Fin d) : ContDiff ℝ ∞ (η i) :=
    (sm.contDiff_fderiv_apply (show (∞:WithTop ℕ∞)+1 ≤ (∞:WithTop ℕ∞) by rfl)).comp
      (contDiff_id.prodMk contDiff_const)
  have hc (i : Fin d) : HasCompactSupport (η i) := cp.fderiv_apply ℝ _
  have dd (i : Fin d) (x : E) :
      iteratedFDeriv ℝ 2 ψ x ![e i,e i] = fderiv ℝ (η i) x (e i) := by
    rw [iteratedFDeriv_two_apply]
    let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i)
    have D : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      ((contDiff_infty.mp sm 2).contDiffAt.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
    change _ = fderiv ℝ (L ∘ fderiv ℝ ψ) x (e i)
    rw [fderiv_comp x L.differentiableAt D,L.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  have integr (i : Fin d) : Integrable (fun x ↦ Φ x * fderiv ℝ (η i) x (e i)) ℒ := by
    have C := ((hs i).continuous_fderiv (by simp)).clm_apply (continuous_const (y:=e i))
    have K := (hc i).fderiv_apply ℝ (e i)
    simpa only [smul_eq_mul,mul_comm] using
      (sourceFundamentalPotential_locallyIntegrable_at_zero hd).integrable_smul_left_of_hasCompactSupport C K
  change (∫ x : E, Φ x * Δ ψ x ∂ℒ) = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp_rw [dd,Finset.mul_sum,integral_finset_sum _ (fun i _ ↦ integr i)]
  have J (i : Fin d) := sourceFundamentalPotential_weakDirectionalDerivative_at_zero hd (e i)
    (η i) (hs i) (hc i) (subset_univ _)
  change ∀ i, (∫ x, Φ x*fderiv ℝ (η i) x (e i) ∂ℒ) = -(∫ x, fderiv ℝ Φ x (e i)*η i x ∂ℒ) at J
  simp_rw [J,Finset.sum_neg_distrib]
  have t (x : E) : (∑ i, fderiv ℝ Φ x (e i) * η i x) = inner ℝ (G x) (gradient ψ x) := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    rw [← gradient_inner_eq_fderiv Φ x,show inner ℝ (G x) (e i) = (G x) i from
      EuclideanSpace.inner_basisFun_real (Fin d) (G x) i]
    have q : η i x = gradient ψ x i := by
      rw [← EuclideanSpace.inner_basisFun_real (Fin d) (gradient ψ x) i]
      exact (gradient_inner_eq_fderiv _ _ _).symm
    rw [q,mul_comm]
  have gi (i : Fin d) : Integrable (fun x ↦ fderiv ℝ Φ x (e i) * η i x) ℒ := by
    simpa only [smul_eq_mul,mul_comm] using
      (sourceFundamentalPotential_direction_locallyIntegrable_at_zero hd (e i))
        |>.integrable_smul_left_of_hasCompactSupport (hs i).continuous (hc i)
  rw [← integral_finset_sum _ (fun i _ ↦ gi i)]
  simp_rw [t]
  exact congrArg Neg.neg (sourceFundamentalPotential_arbitrary_test_flux_at_zero hd sm cp)

theorem sourceFundamentalPotential_dirac_distribution (hd : 2 ≤ d) (p : E)
    {ψ : E → ℝ} (sm : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ) :
    (∫ x : E, sourceFundamentalPotential p x * Δ ψ x ∂ℒ) = -(fundamentalFluxConstant d*ψ p) := by
  let φ (x : E) := ψ (x+p)
  have sφ : ContDiff ℝ ∞ φ := sm.comp (contDiff_id.add contDiff_const)
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall p).mp cp.isBounded
  have cφ : HasCompactSupport φ := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:E) R) isClosed_closedBall
    intro x hx
    change ψ (x+p) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hx
    have j := hR h
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using j
  let f (x : E) := sourceFundamentalPotential p x * Δ ψ x
  have h (x : E) : f (x+p) = sourceFundamentalPotential 0 x * Δ φ x := by
    have L := laplacian_translated_test ψ (-p) x
    simp only [sub_neg_eq_add] at L
    unfold f sourceFundamentalPotential
    rw [add_sub_cancel_right,sub_zero,show Δ φ x = Δ ψ (x+p) from L]
  change (∫ x, f x ∂ℒ) = _
  rw [← integral_add_right_eq_self f p]
  simp_rw [h]
  simpa only [φ,zero_add] using sourceFundamentalPotential_dirac_distribution_at_zero hd sφ cφ

#print axioms sourceFundamentalPotential_dirac_distribution
end
end WassersteinHarmonicMapUniqueness
