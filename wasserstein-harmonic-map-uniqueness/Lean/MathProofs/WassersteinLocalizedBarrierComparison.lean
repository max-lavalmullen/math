import MathProofs.WassersteinDistributionalLaplace
import MathProofs.WassersteinBoundaryBarrier
import MathProofs.WassersteinHarmonicLiftTrace
import MathProofs.WassersteinEuclideanWeakPoisson

/-! A local Laplacian sign is sufficient where the positive-part test
can be nonzero. This avoids requiring that a cutoff of an annular
barrier remain superharmonic on the entire source. -/
open MeasureTheory Set Filter InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

private theorem local_smooth_laplacian_continuous {k : E → ℝ} (h : ContDiff ℝ ∞ k) :
    Continuous (Δ k) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  refine continuous_finset_sum _ (fun i _ ↦ ?_)
  have hc := (contDiff_infty.mp h 2).continuous_iteratedFDeriv'
  fun_prop

private theorem local_laplacian_eq_zero_outside_tsupport {k : E → ℝ} {x : E}
    (hx : x ∉ tsupport k) : Δ k x = 0 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  have z : iteratedFDeriv ℝ 2 k x = 0 := by
    by_contra nz
    exact hx (support_iteratedFDeriv_subset 2 nz)
  simp [z]

theorem weak_scalar_laplace_pairing {Ω : Set E} {u : E → ℝ} {G : E → E}
    (mu : MemLp u 2 ℒ) (mg : MemLp G 2 ℒ) (Gm : Measurable G)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z u (directionGrad G z))
    {ψ : E → ℝ} (sm : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ)
    (supp : tsupport ψ ⊆ Ω) :
    (∫ x, u x * Δ ψ x) = -(∫ x, inner ℝ (G x) (gradient ψ x)) := by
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

theorem graph_laplace_pairing (v : zeroDirichletGraph (Set.univ : Set E)) {ψ : E → ℝ}
    (sm : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ) :
    (∫ x, inner ℝ (gradient ψ x) (v.val.2 x)) = -(∫ x, v.val.1 x * Δ ψ x) := by
  have q := weak_scalar_laplace_pairing (Lp.memLp v.val.1) (Lp.memLp v.val.2)
    (Lp.stronglyMeasurable v.val.2).measurable (dirichletGraph_actual_weak_gradient v)
    sm cp (subset_univ _)
  have e : (∫ x, inner ℝ (gradient ψ x) (v.val.2 x)) =
      ∫ x, inner ℝ (v.val.2 x) (gradient ψ x) :=
    integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)
  rw [e,← neg_neg (∫ x, inner ℝ (v.val.2 x) (gradient ψ x)),← q]

theorem dirichlet_test_pair_upper_exact {Ω : Set E} {R : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ closedBall 0 R) (hd : 0 < d) (a : U × V)
    (hadm : w_comp_pair (w_positive_detector_contDiff 0) (w_positive_detector_zero le_rfl le_rfl)
      (w_positive_detector_lip 0) (fun s ↦ (w_positive_detector_deriv_bounds 0 s).2) a
        ∈ zeroDirichletGraph Ω)
    (hsub : let b : zeroDirichletGraph Ω := ⟨_,hadm⟩
      (∫ x : E, inner ℝ (a.2 x) (b.val.2 x)) ≤ 0) :
    ∀ᵐ x ∂ℒ, a.1 x ≤ 0 := by
  let p := w_positive_detector 0
  let ps := w_positive_detector_contDiff (K := 0)
  let p0 : p 0 = 0 := w_positive_detector_zero le_rfl le_rfl
  let lip : LipschitzWith 1 p := w_positive_detector_lip 0
  let c (x : E) := deriv p (a.1 x)
  have cm : AEStronglyMeasurable c ℒ :=
    (ps.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable a.1)
  have cb : ∀ᵐ x ∂ℒ, ‖c x‖ ≤ 1 :=
    Eventually.of_forall fun _ ↦ (w_positive_detector_deriv_bounds 0 _).2
  let b : zeroDirichletGraph Ω := ⟨_,hadm⟩
  have A : ∀ᵐ x ∂ℒ, b.val.1 x = p (a.1 x) := lip.coeFn_compLp p0 a.1
  have B : ∀ᵐ x ∂ℒ, b.val.2 x = c x • a.2 x := w_l2_smul_ae c a.2 cm cb
  let I (x : E) := inner ℝ (a.2 x) (b.val.2 x)
  have Ieq : ∀ᵐ x ∂ℒ, I x = c x * ‖a.2 x‖^2 := B.mono fun x bx ↦ by
    simp [I,bx,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have ipos : 0 ≤ᵐ[ℒ] I := Ieq.mono fun x hx ↦ by
    rw [Pi.zero_apply,hx]
    exact mul_nonneg (w_positive_detector_deriv_bounds 0 _).1 (sq_nonneg _)
  have iz : (∫ x, I x) = 0 := le_antisymm hsub (integral_nonneg_of_ae ipos)
  have J := (integral_eq_zero_iff_of_nonneg_ae ipos (L2.integrable_inner a.2 b.val.2)).mp iz
  have z : b.val.2 = 0 := by
    apply Lp.ext
    filter_upwards [B,Ieq,J,Lp.coeFn_zero E 2 ℒ] with x h₁ h₂ h₃ h₄
    rw [h₄,h₁]
    change I x = 0 at h₃
    rw [h₂] at h₃
    rcases mul_eq_zero.mp h₃ with z|z
    · simp [z]
    · have zz : a.2 x = 0 := norm_eq_zero.mp (pow_eq_zero z)
      simp [zz]
  have zb : b.val.1 = 0 := by
    have q := zeroDirichletGraph_poincare hR hΩ hd b
    rw [z,norm_zero,mul_zero] at q
    exact norm_eq_zero.mp (le_antisymm q (norm_nonneg _))
  have B0 : ∀ᵐ x ∂ℒ, b.val.1 x = 0 := by
    rw [zb]
    exact Lp.coeFn_zero ℝ 2 ℒ
  filter_upwards [A,B0] with x hx hy
  by_contra hn
  exact (ne_of_gt (w_positive_detector_pos le_rfl (lt_of_not_ge hn))) (hx.symm.trans hy)

set_option maxHeartbeats 1800000 in
theorem dirichlet_localized_barrier_comparison {Ω : Set E} {R : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ closedBall 0 R) (hd : 0 < d)
    (a : zeroDirichletGraph Ω)
    {f w : E → ℝ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w)
    {S : Set E} (sclosed : IsClosed S) (sinside : S ⊆ Ω)
    (w₀ : ∀ x ∉ S, 0 ≤ w x)
    (hh : ∀ b : zeroDirichletGraph Ω,
        (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) =
          -(∫ x : E, inner ℝ (gradient f x) (b.val.2 x)))
    (loc : ∀ᵐ x ∂ℒ, w x < a.val.1 x → Δ (f+w) x ≤ 0) :
    ∀ᵐ x ∂ℒ, a.val.1 x ≤ w x := by
  let v := w_smooth_pair w hw hcw
  let g := a.val-v
  have hadm := dirichlet_smooth_boundary_barrier_admissible (Ω := Ω) (w_positive_detector_contDiff 0)
    (w_positive_detector_zero (K := 0) le_rfl le_rfl) (w_positive_detector_lip 0)
    (fun s ↦ (w_positive_detector_deriv_bounds 0 s).2)
    (fun s hs ↦ w_positive_detector_zero le_rfl hs) w hw hcw sclosed sinside w₀ a
  have vg : ∀ᵐ x ∂ℒ, v.2 x = gradient w x := (smooth_gradient_l2 hw hcw).coeFn_toLp
  have vz : ∀ᵐ x ∂ℒ, v.1 x = w x := (smooth_test_l2 hw hcw).coeFn_toLp
  have G : ∀ᵐ x ∂ℒ, g.1 x = a.val.1 x-w x := by
    filter_upwards [Lp.coeFn_sub a.val.1 v.1,vz] with x e h
    change (a.val.1-v.1) x = _
    rw [e,Pi.sub_apply,h]
  let b : zeroDirichletGraph Ω := ⟨_,hadm⟩
  have bv : ∀ᵐ x ∂ℒ, b.val.1 x = w_positive_detector 0 (g.1 x) :=
    (w_positive_detector_lip 0).coeFn_compLp (w_positive_detector_zero le_rfl le_rfl) g.1
  have lapcompact (k : E → ℝ) (hc : HasCompactSupport k) : HasCompactSupport (Δ k) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx ↦ by by_contra h; exact hx (local_laplacian_eq_zero_outside_tsupport h)) (isClosed_tsupport _))
  have hsub : (∫ x, inner ℝ (g.2 x) (b.val.2 x)) ≤ 0 := by
    have ve : (∫ x : E, inner ℝ (v.2 x) (b.val.2 x)) =
        ∫ x : E, inner ℝ (gradient w x) (b.val.2 x) :=
      integral_congr_ae (vg.mono fun x hx ↦ congrArg (fun u ↦ inner ℝ u (b.val.2 x)) hx)
    rw [← L2.inner_def]
    change inner ℝ (a.val.2 - v.2) b.val.2 ≤ 0
    rw [inner_sub_left,L2.inner_def,L2.inner_def,ve,hh b]
    let bu : zeroDirichletGraph (Set.univ : Set E) :=
      ⟨b.val,zeroDirichletGraph_mono (subset_univ _) b.property⟩
    rw [show b.val.2 = bu.val.2 from rfl,graph_laplace_pairing bu hf hcf,
      graph_laplace_pairing bu hw hcw,neg_neg,sub_neg_eq_add]
    rw [← integral_add]
    · apply integral_nonpos_of_ae
      filter_upwards [G,bv,loc] with x gx bx lx
      change bu.val.1 x * Δ f x + bu.val.1 x * Δ w x ≤ 0
      rw [← mul_add,← ((contDiff_infty.mp hf 2).contDiffAt).laplacian_add ((contDiff_infty.mp hw 2).contDiffAt)]
      change b.val.1 x * Δ (f+w) x ≤ 0
      rw [bx,gx]
      by_cases z : a.val.1 x-w x ≤ 0
      · simp [w_positive_detector_zero le_rfl z]
      · exact mul_nonpos_of_nonneg_of_nonpos
          (w_positive_detector_pos le_rfl (lt_of_not_ge z)).le (lx (by linarith))
    · have m : MemLp (Δ f) 2 ℒ :=
        (local_smooth_laplacian_continuous hf).memLp_of_hasCompactSupport (lapcompact f hcf)
      exact memLp_one_iff_integrable.mp (m.mul' (Lp.memLp bu.val.1))
    · have m : MemLp (Δ w) 2 ℒ :=
        (local_smooth_laplacian_continuous hw).memLp_of_hasCompactSupport (lapcompact w hcw)
      exact memLp_one_iff_integrable.mp (m.mul' (Lp.memLp bu.val.1))
  have test := dirichlet_test_pair_upper_exact hR hΩ hd g hadm hsub
  filter_upwards [G,test] with x gx h
  exact sub_nonpos.mp (gx ▸ h)

#print axioms weak_scalar_laplace_pairing
#print axioms graph_laplace_pairing
#print axioms dirichlet_test_pair_upper_exact
#print axioms dirichlet_localized_barrier_comparison
end
end WassersteinHarmonicMapUniqueness
