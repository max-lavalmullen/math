import MathProofs.WassersteinLaplacianGradient
import MathProofs.WassersteinWeakHarmonicMollify

/-! A weak harmonic scalar Sobolev function annihilates the Laplacian of
the actual compact smooth tests. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem weak_harmonic_annihilates_laplace {Ω : Set E} {u : E → ℝ} {G : E → E}
    (mu : MemLp u 2 ℒ) (mg : MemLp G 2 ℒ) (Gm : Measurable G)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z u (directionGrad G z))
    (harm : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∫ x, inner ℝ (G x) (gradient η x)) = 0)
    {ψ : E → ℝ} (sm : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ)
    (supp : tsupport ψ ⊆ Ω) :
    (∫ x, u x * Δ ψ x) = 0 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let η (i : Fin d) := fun x : E ↦ fderiv ℝ ψ x (e i)
  have hs (i : Fin d) : ContDiff ℝ ∞ (η i) := by
    exact (sm.contDiff_fderiv_apply (show (∞:WithTop ℕ∞)+1 ≤ ∞ by rfl)).comp
      (contDiff_id.prodMk contDiff_const)
  have hc (i : Fin d) : HasCompactSupport (η i) := cp.fderiv_apply ℝ _
  have ht (i : Fin d) : tsupport (η i) ⊆ Ω := by
    refine (closure_minimal ?_ (isClosed_tsupport ψ)).trans supp
    intro x hx
    by_contra hn
    exact hx (by simp [η,fderiv_of_notMem_tsupport ℝ hn])
  have dd (i : Fin d) (x : E) :
      iteratedFDeriv ℝ 2 ψ x ![e i,e i] = fderiv ℝ (η i) x (e i) := by
    rw [iteratedFDeriv_two_apply]
    let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i)
    have D : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      ((contDiff_infty.mp sm 2).contDiffAt.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
    change _ = fderiv ℝ (L ∘ fderiv ℝ ψ) x (e i)
    rw [fderiv_comp x L.differentiableAt D,L.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  have integr (i : Fin d) : Integrable (fun x ↦ u x * fderiv ℝ (η i) x (e i)) ℒ := by
    have m : MemLp (fun x ↦ fderiv ℝ (η i) x (e i)) 2 ℒ :=
      (((hs i).continuous_fderiv (by simp)).clm_apply continuous_const)
        |>.memLp_of_hasCompactSupport ((hc i).fderiv_apply ℝ _)
    have h : MemLp (fun x ↦ u x * fderiv ℝ (η i) x (e i)) 1 ℒ := m.mul' mu
    exact memLp_one_iff_integrable.mp h
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp_rw [dd,Finset.mul_sum,integral_finset_sum _ (fun i _ ↦ integr i)]
  have J (i : Fin d) := weak (e i) (η i) (hs i) (hc i) (ht i)
  simp_rw [J,Finset.sum_neg_distrib]
  rw [neg_eq_zero]
  have t (x : E) : (∑ i, directionGrad G (e i) x * η i x) = inner ℝ (G x) (gradient ψ x) := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    rw [show directionGrad G (e i) x = (G x) i from EuclideanSpace.inner_basisFun_real (Fin d) (G x) i]
    have q : η i x = gradient ψ x i := by
      rw [← EuclideanSpace.inner_basisFun_real (Fin d) (gradient ψ x) i]
      exact (gradient_inner_eq_fderiv _ _ _).symm
    rw [q,mul_comm]
  have gi (i : Fin d) : Integrable (fun x ↦ directionGrad G (e i) x * η i x) ℒ := by
    have Ig : Integrable (fun x ↦ ‖G x‖^2) ℒ := by
      have q : MemLp (fun x ↦ ‖G x‖) 2 ℒ := mg.norm
      exact (memLp_two_iff_integrable_sq q.1).1 q
    have H : MemLp (fun x ↦ directionGrad G (e i) x * η i x) 1 ℒ :=
      (smooth_test_l2 (hs i) (hc i)).mul' (directionGrad_memLp Gm Ig _)
    exact memLp_one_iff_integrable.mp H
  rw [← integral_finset_sum _ (fun i _ ↦ gi i)]
  simp_rw [t]
  exact harm ψ sm cp supp

#print axioms weak_harmonic_annihilates_laplace
end
end WassersteinHarmonicMapUniqueness
