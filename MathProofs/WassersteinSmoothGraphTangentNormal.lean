import MathProofs.WassersteinRellichSmoothEpigraph
import MathProofs.WassersteinQuadraticTangency
import MathProofs.WassersteinTangentBallGeometry

open Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
open MathProofs.WassersteinQuadraticTangency MathProofs.WassersteinTangentBallGeometry
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ

def inwardRellichUnitNormal (i : Fin (d+1)) (g : X → ℝ) (x : X) : E :=
  let v := rellichVerticalSplit i (-gradient g x,1)
  ‖v‖⁻¹ • v

theorem rellichVerticalSplit_norm_fst_le (i : Fin (d+1)) (z : P) :
    ‖z.1‖ ≤ ‖rellichVerticalSplit i z‖ := by
  have h := rellichVerticalSplit_inner i z z
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  linarith only [h,mul_self_nonneg z.2]

theorem inwardRellichUnitNormal_norm (i : Fin (d+1)) (g : X → ℝ) (x : X) :
    ‖inwardRellichUnitNormal i g x‖ = 1 := by
  let v := rellichVerticalSplit i (-gradient g x,1)
  have vn : ‖v‖ ≠ 0 := by
    intro hv
    have heq := rellichVerticalSplit_inner i ((-gradient g x,1):P) ((-gradient g x,1):P)
    change ⟪v,v⟫_ℝ = ⟪-gradient g x,-gradient g x⟫_ℝ + (1:ℝ)*1 at heq
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv] at heq
    nlinarith
  change ‖‖v‖⁻¹ • v‖ = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ vn]

set_option maxHeartbeats 1200000 in
theorem smooth_graph_tangent_quadratic_side (i : Fin (d+1)) {g : X → ℝ}
    {x y : X} {t M : ℝ} (M0 : 0 ≤ M) (hy : g y ≤ t)
    (hT : -(M*‖y-x‖^2) ≤ g y-g x-fderiv ℝ g x (y-x)) :
    -(M*(dist (rellichVerticalSplit i (y,t)) (rellichGraphPoint i g x))^2) ≤
      inner ℝ (rellichVerticalSplit i (y,t)-rellichGraphPoint i g x) (inwardRellichUnitNormal i g x) := by
  let A := rellichVerticalSplit i
  let p := rellichGraphPoint i g x
  let z := A (y,t)
  let v := A (-gradient g x,1)
  change -(M*dist z p^2) ≤ ⟪z-p,‖v‖⁻¹ • v⟫_ℝ
  have he : z-p = A (y-x,t-g x) := by
    change A (y,t)-A (x,g x) = _
    rw [← map_sub]
    rfl
  have proj : ‖y-x‖ ≤ dist z p := by
    rw [dist_eq_norm,he]
    exact rellichVerticalSplit_norm_fst_le i (y-x,t-g x)
  have v1 : 1 ≤ ‖v‖ := by
    have eq := rellichVerticalSplit_inner i ((-gradient g x,1):P) ((-gradient g x,1):P)
    change ⟪v,v⟫_ℝ = ⟪-gradient g x,-gradient g x⟫_ℝ + (1:ℝ)*1 at eq
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at eq
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
    nlinarith
  have inn : ⟪z-p,v⟫_ℝ = t-g x-fderiv ℝ g x (y-x) := by
    rw [he]
    change ⟪A (y-x,t-g x),A (-gradient g x,1)⟫_ℝ = _
    rw [rellichVerticalSplit_inner]
    simp only [inner_neg_right,mul_one]
    rw [real_inner_comm,gradient_inner_eq_fderiv]
    ring
  have hZ : -(M*dist z p^2) ≤ ⟪z-p,v⟫_ℝ := by
    have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) proj 2) M0
    rw [inn]
    linarith
  have iv0 := inv_nonneg.mpr (norm_nonneg v)
  have iv1 : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ v1
  have Mz := mul_nonneg M0 (sq_nonneg (dist z p))
  rw [real_inner_smul_right]
  calc
    _ ≤ ‖v‖⁻¹ * (-(M*dist z p^2)) := by nlinarith only [Mz,iv1,mul_le_mul_of_nonneg_right iv1 Mz]
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ iv0

#print axioms inwardRellichUnitNormal_norm
#print axioms smooth_graph_tangent_quadratic_side
end
end WassersteinHarmonicMapUniqueness
