import MathProofs.WassersteinLaplacianGradient
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! The exact scale derivative of the actual compact radial average is
minus the Laplacian of an actual compact test primitive. -/
open MeasureTheory Set Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

def radialKernelScale (r : ℝ) (x : E) : ℝ :=
  r ^ (-(d:ℤ)) * harmonicRadialKernel (r⁻¹ • x)

def radialPrimitiveScale (r : ℝ) (x : E) : ℝ :=
  (r * r ^ (-(d:ℤ))) * harmonicRadialPrimitive (r⁻¹ • x)

theorem smooth_radial_primitive_scale (r : ℝ) :
    ContDiff ℝ ∞ (radialPrimitiveScale (d := d) r) := by
  exact contDiff_const.mul (harmonicRadialPrimitive_smooth.comp (contDiff_id.const_smul _))

theorem radial_primitive_scale_gradient {r : ℝ} (hr : r ≠ 0) (x : E) :
    gradient (radialPrimitiveScale r) x =
      ((r ^ (-(d:ℤ)) * r⁻¹) * harmonicRadialKernel (r⁻¹ • x)) • x := by
  let P := harmonicRadialPrimitive (d := d)
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  let a := r * r ^ (-(d:ℤ))
  have sm : Differentiable ℝ P := (contDiff_infty.mp harmonicRadialPrimitive_smooth 1).differentiable le_rfl
  apply ext_inner_right ℝ
  intro z
  rw [gradient_inner_eq_fderiv,real_inner_smul_left]
  have e : radialPrimitiveScale (d := d) r = fun y ↦ a * P (L y) := rfl
  rw [e]
  have H : HasFDerivAt (fun y ↦ a * P (L y)) (a • (fderiv ℝ P (L x)).comp L) x :=
    ((sm (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_smul a
  rw [H.fderiv,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  change a * fderiv ℝ P (r⁻¹ • x) (r⁻¹ • z) = _
  rw [← gradient_inner_eq_fderiv,harmonicRadialPrimitive_gradient,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right]
  dsimp [a]
  field_simp [hr]
  ring

theorem radial_primitive_scale_laplacian {r : ℝ} (hr : r ≠ 0) (x : E) :
    Δ (radialPrimitiveScale r) x =
      (r ^ (-(d:ℤ)) * r⁻¹) * ((d:ℝ) * harmonicRadialKernel (r⁻¹ • x) +
        fderiv ℝ harmonicRadialKernel (r⁻¹ • x) (r⁻¹ • x)) := by
  let b := r ^ (-(d:ℤ)) * r⁻¹
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  let K := harmonicRadialKernel (d := d)
  have sm : Differentiable ℝ K := (contDiff_infty.mp harmonicRadialKernel_smooth 1).differentiable le_rfl
  have gD : Differentiable ℝ (fun y ↦ b*K (L y)) :=
    fun y ↦ (((sm (L y)).hasFDerivAt.comp y L.hasFDerivAt).const_smul b).differentiableAt
  rw [laplacian_of_radial_vector_gradient (contDiff_infty.mp (smooth_radial_primitive_scale r) 2)
    gD (radial_primitive_scale_gradient hr)]
  have h : HasFDerivAt (fun y ↦ b*K (L y)) (b • (fderiv ℝ K (L x)).comp L) x :=
    ((sm (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_smul b
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,L,ContinuousLinearMap.id_apply]
  change (d:ℝ)*(b*K (r⁻¹ • x)) + b * fderiv ℝ K (r⁻¹ • x) (r⁻¹ • x) = _
  ring

theorem radial_kernel_scale_derivative {r : ℝ} (hr : 0 < r) (x : E) :
    HasDerivAt (fun s ↦ radialKernelScale s x) (-(Δ (radialPrimitiveScale r)) x) r := by
  let K := harmonicRadialKernel (d := d)
  let z := r⁻¹ • x
  let b := r ^ (-(d:ℤ)) * r⁻¹
  have sm : Differentiable ℝ K := (contDiff_infty.mp harmonicRadialKernel_smooth 1).differentiable le_rfl
  have h1 := (hasDerivAt_inv hr.ne').smul_const x
  have h2 := (sm z).hasFDerivAt.comp_hasDerivAt r h1
  have h3 := hasDerivAt_zpow (-(d:ℤ)) r (Or.inl hr.ne')
  have H := h3.mul h2
  rw [radial_primitive_scale_laplacian hr.ne']
  convert H using 1
  simp only [Function.comp_apply,Int.cast_neg,Int.cast_natCast]
  change -(b*((d:ℝ)*K z + fderiv ℝ K z z)) =
    (-(d:ℝ))*r ^ (-(d:ℤ)-1)*K z +
      r ^ (-(d:ℤ)) * fderiv ℝ K z ((-(r^2)⁻¹) • x)
  have v : (-(r^2)⁻¹) • x = (-r⁻¹) • z := by
    rw [show (-r⁻¹:ℝ) • z = ((-r⁻¹)*r⁻¹) • x from smul_smul _ _ _]
    congr 1
    field_simp [hr.ne'] <;> ring
  rw [v,zpow_sub₀ hr.ne',zpow_one,div_eq_mul_inv]
  simp only [map_smul,smul_eq_mul]
  dsimp [b]
  ring

#print axioms radial_primitive_scale_gradient
#print axioms radial_primitive_scale_laplacian
#print axioms radial_kernel_scale_derivative
end
end WassersteinHarmonicMapUniqueness
