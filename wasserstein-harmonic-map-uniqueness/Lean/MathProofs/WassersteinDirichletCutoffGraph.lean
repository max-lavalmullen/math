import MathProofs.WassersteinDirichletChartPullback
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! A compact smooth cutoff localizes the actual zero-Dirichlet graph,
with the exact weak gradient product rule. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem gradient_scalar_product {f χ : E → ℝ} {x : E}
    (fs : DifferentiableAt ℝ f x) (cs : DifferentiableAt ℝ χ x) :
    gradient (χ*f) x = χ x • gradient f x + f x • gradient χ x := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    gradient_inner_eq_fderiv,gradient_inner_eq_fderiv,gradient_inner_eq_fderiv,
    fderiv_mul cs fs]
  simp [mul_comm,add_comm]

def cutoffScalarFiber (χ : E → ℝ) (x : E) : ℝ →L[ℝ] ℝ := χ x • ContinuousLinearMap.id ℝ ℝ
def cutoffVectorFiber (χ : E → ℝ) (x : E) : E →L[ℝ] E := χ x • ContinuousLinearMap.id ℝ E
def cutoffGradientFiber (χ : E → ℝ) (x : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (gradient χ x)

theorem cutoffScalarFiber_apply (χ : E → ℝ) (x : E) (u : ℝ) :
    cutoffScalarFiber χ x u = χ x * u := rfl
theorem cutoffVectorFiber_apply (χ : E → ℝ) (x : E) (u : E) :
    cutoffVectorFiber χ x u = χ x • u := rfl
theorem cutoffGradientFiber_apply (χ : E → ℝ) (x : E) (u : ℝ) :
    cutoffGradientFiber χ x u = u • gradient χ x := rfl

def cutoffScalarLp {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) {M : ℝ} (B : ∀ x, ‖χ x‖ ≤ M) :
    U →L[ℝ] U :=
  boundedFiberLp (cutoffScalarFiber χ)
    (fun f => ((cs.continuous.aestronglyMeasurable).mul (Lp.aestronglyMeasurable f)))
    (fun x u => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (B x) (norm_nonneg u)))

def cutoffVectorLp {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) {M : ℝ} (B : ∀ x, ‖χ x‖ ≤ M) :
    V →L[ℝ] V :=
  boundedFiberLp (cutoffVectorFiber χ)
    (fun f => cs.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (fun x u => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (B x) (norm_nonneg u)))

def cutoffGradientLp {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) {N : ℝ}
    (B : ∀ x, ‖gradient χ x‖ ≤ N) : U →L[ℝ] V :=
  boundedFiberLp (B := N) (cutoffGradientFiber χ)
    (fun f => (Lp.aestronglyMeasurable f).smul
      (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (cs.continuous_fderiv (by simp)) : Continuous (gradient χ)).aestronglyMeasurable))
    (fun x u => by
      rw [cutoffGradientFiber_apply,mul_comm N]
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (B x) (norm_nonneg u)))

def dirichletCutoffPair {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) {M N : ℝ}
    (B : ∀ x, ‖χ x‖ ≤ M) (G : ∀ x, ‖gradient χ x‖ ≤ N) (a : U × V) : U × V :=
  (cutoffScalarLp cs B a.1,cutoffVectorLp cs B a.2 + cutoffGradientLp cs G a.1)

theorem dirichletCutoffPair_continuous {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) {M N : ℝ}
    (B : ∀ x, ‖χ x‖ ≤ M) (G : ∀ x, ‖gradient χ x‖ ≤ N) :
    Continuous (dirichletCutoffPair cs B G) :=
  ((cutoffScalarLp cs B).continuous.comp continuous_fst).prodMk
    (((cutoffVectorLp cs B).continuous.comp continuous_snd).add
      ((cutoffGradientLp cs G).continuous.comp continuous_fst))

theorem cutoffPair_scalar_ae {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) {M N : ℝ}
    (B : ∀ x, ‖χ x‖ ≤ M) (G : ∀ x, ‖gradient χ x‖ ≤ N) (a : U × V) :
    ⇑(dirichletCutoffPair cs B G a).1 =ᵐ[ℒ] (fun x => χ x*a.1 x) := by
  unfold dirichletCutoffPair cutoffScalarLp
  exact boundedFiberLp_coe _ _ _ _

set_option maxHeartbeats 1200000 in
theorem cutoffPair_gradient_ae {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) {M N : ℝ}
    (B : ∀ x, ‖χ x‖ ≤ M) (G : ∀ x, ‖gradient χ x‖ ≤ N) (a : U × V) :
    ⇑(dirichletCutoffPair cs B G a).2 =ᵐ[ℒ]
      (fun x => χ x • a.2 x + a.1 x • gradient χ x) := by
  have h : ⇑(cutoffVectorLp cs B a.2) =ᵐ[ℒ] (fun x => χ x • a.2 x) := by
    unfold cutoffVectorLp
    exact boundedFiberLp_coe (cutoffVectorFiber χ) _ _ a.2
  have i : ⇑(cutoffGradientLp cs G a.1) =ᵐ[ℒ] (fun x => a.1 x • gradient χ x) := by
    unfold cutoffGradientLp
    exact boundedFiberLp_coe (cutoffGradientFiber χ) _ _ a.1
  filter_upwards [h,i,Lp.coeFn_add (cutoffVectorLp cs B a.2) (cutoffGradientLp cs G a.1)]
    with x hx ix jx
  change (cutoffVectorLp cs B a.2 + cutoffGradientLp cs G a.1) x = _
  simp only [jx,Pi.add_apply,hx,ix]

theorem dirichletCutoffPair_mem {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) {M N : ℝ}
    (B : ∀ x, ‖χ x‖ ≤ M) (G : ∀ x, ‖gradient χ x‖ ≤ N)
    {Ω : Set E} (a : zeroDirichletGraph Ω) :
    dirichletCutoffPair cs B G a.val ∈ zeroDirichletGraph (Ω ∩ tsupport χ) := by
  let S := (zeroDirichletGraph (Ω ∩ tsupport χ) : Set (U × V))
  have hc : IsClosed ((dirichletCutoffPair cs B G) ⁻¹' S) :=
    (zeroDirichletGraph_closed _).preimage (dirichletCutoffPair_continuous cs B G)
  have hm : (smoothScalarGradientGraph Ω : Set (U × V)) ⊆ (dirichletCutoffPair cs B G) ⁻¹' S := by
    rintro _ ⟨f,fs,fc,sub,rfl⟩
    let g := χ*f
    have gs : ContDiff ℝ ∞ g := cs.mul fs
    have gc : HasCompactSupport g := fc.mul_left
    have gΩ : tsupport g ⊆ Ω ∩ tsupport χ := by
      apply subset_inter
      · exact tsupport_mul_subset_right.trans sub
      · exact tsupport_mul_subset_left
    change dirichletCutoffPair cs B G _ ∈ closure (smoothScalarGradientGraph (Ω ∩ tsupport χ) : Set (U × V))
    apply subset_closure
    refine ⟨g,gs,gc,gΩ,?_⟩
    apply Prod.ext <;> apply Lp.ext
    · filter_upwards [cutoffPair_scalar_ae cs B G
        ((smooth_test_l2 fs fc).toLp f,(smooth_gradient_l2 fs fc).toLp (gradient f)),
        (smooth_test_l2 fs fc).coeFn_toLp,(smooth_test_l2 gs gc).coeFn_toLp] with x h i j
      rw [h,i,j]
      rfl
    · filter_upwards [cutoffPair_gradient_ae cs B G
        ((smooth_test_l2 fs fc).toLp f,(smooth_gradient_l2 fs fc).toLp (gradient f)),
        (smooth_test_l2 fs fc).coeFn_toLp,(smooth_gradient_l2 fs fc).coeFn_toLp,
        (smooth_gradient_l2 gs gc).coeFn_toLp] with x h i j k
      rw [h,i,j,k]
      exact (gradient_scalar_product (fs.differentiable (by simp) x) (cs.differentiable (by simp) x)).symm
  exact closure_minimal hm hc a.property

#print axioms dirichletCutoffPair_mem
#print axioms cutoffPair_gradient_ae
end
end WassersteinHarmonicMapUniqueness
