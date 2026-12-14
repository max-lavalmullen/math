import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set
open scoped InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 400000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

local notation "H[" e "]" => (ℝ ∙ e)ᗮ

def sphereCapDomain (e : F) (R : ℝ) : Set H[e] :=
  {z | ‖z‖ ≤ R ∧ (R/2)^2 ≤ R^2 - ‖z‖^2}

def sphereCapGraph (e : F) (R : ℝ) (z : H[e]) : F :=
  (z : F) + Real.sqrt (R^2 - ‖z‖^2) • e

theorem sphere_cap_height_lipschitz {R a b u v : ℝ} (R0 : 0 < R)
    (ha : R/2 ≤ a) (hb : R/2 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : u ≤ R) (hV : v ≤ R)
    (hA : a^2 = R^2-u^2) (hB : b^2 = R^2-v^2) :
    |a-b| ≤ 2 * |u-v| := by
  have e : |a-b| * (a+b) = |u-v| * (u+v) := calc
    _ = |a^2-b^2| := by
      rw [show a^2-b^2 = (a-b)*(a+b) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ a+b)]
    _ = |v^2-u^2| := by rw [hA,hB]; congr 1; ring
    _ = _ := by
      rw [show v^2-u^2 = (v-u)*(u+v) by ring,abs_mul,abs_sub_comm v u,
        abs_of_nonneg (add_nonneg hu hv)]
  apply (mul_le_mul_right R0).mp
  calc
    |a-b| * R ≤ |a-b| * (a+b) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |u-v| * (u+v) := e
    _ ≤ |u-v| * (2*R) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = (2*|u-v|)*R := by ring

theorem sphereCapDomain_isCompact (e : F) (R : ℝ) : IsCompact (sphereCapDomain e R) := by
  apply (isCompact_closedBall (0 : H[e]) R).of_isClosed_subset
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_const.sub (continuous_norm.pow 2)))
  · intro z hz
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1

theorem sphereCapGraph_lipschitzOn (e : F) (e1 : ‖e‖ = 1) {R : ℝ} (R0 : 0 < R) :
    LipschitzOnWith 3 (sphereCapGraph e R) (sphereCapDomain e R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  let a := Real.sqrt (R^2-‖z‖^2)
  let b := Real.sqrt (R^2-‖w‖^2)
  have za : a^2 = R^2-‖z‖^2 := Real.sq_sqrt ((sq_nonneg (R/2)).trans hz.2)
  have wb : b^2 = R^2-‖w‖^2 := Real.sq_sqrt ((sq_nonneg (R/2)).trans hw.2)
  have ha : R/2 ≤ a := by
    have an : 0 ≤ a := Real.sqrt_nonneg _
    nlinarith [hz.2,mul_self_le_mul_self_iff (show 0 ≤ R/2 by positivity) an]
  have hb : R/2 ≤ b := by
    have bn : 0 ≤ b := Real.sqrt_nonneg _
    nlinarith [hw.2,mul_self_le_mul_self_iff (show 0 ≤ R/2 by positivity) bn]
  have L := (sphere_cap_height_lipschitz R0 ha hb (norm_nonneg z) (norm_nonneg w)
    hz.1 hw.1 za wb).trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (by norm_num : (0:ℝ) ≤ 2))
  rw [dist_eq_norm,dist_eq_norm]
  change ‖((z:F) + a • e) - ((w:F) + b • e)‖ ≤ (3:ℝ)*‖z-w‖
  have Z : ((z:F) + a • e) - ((w:F) + b • e) = ((z:F) - (w:F)) + (a-b) • e := by
    rw [sub_smul]; abel
  rw [Z]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, e1, mul_one, Real.norm_eq_abs]
  change ‖z-w‖ + |a-b| ≤ 3*‖z-w‖
  linarith

theorem sphere_cap_graph_covers (e : F) (e1 : ‖e‖ = 1) {R : ℝ} (R0 : 0 < R) :
    (Metric.sphere (0:F) R ∩ {x | R/2 ≤ ⟪e,x⟫_ℝ}) ⊆
      sphereCapGraph e R '' sphereCapDomain e R := by
  intro x hx
  let K : Submodule ℝ F := ℝ ∙ e
  let z : H[e] := Kᗮ.orthogonalProjection x
  let t : ℝ := ⟪e,x⟫_ℝ
  have tp : K.starProjection x = t • e := by
    simp [K,t,Submodule.starProjection_singleton,e1]
  have dec : t • e + (z:F) = x := by
    rw [← tp]
    exact K.starProjection_add_starProjection_orthogonal x
  have tx : R/2 ≤ t := hx.2
  have t0 : 0 ≤ t := (by positivity : 0 ≤ R/2).trans tx
  have nx : ‖x‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hx.1
  have hzR : ‖z‖ ≤ R := (Kᗮ.norm_orthogonalProjection_apply_le x).trans_eq nx
  have weights := Submodule.norm_sq_eq_add_norm_sq_starProjection x K
  rw [nx,tp,norm_smul,Real.norm_of_nonneg t0,e1,mul_one] at weights
  change R^2 = t^2 + ‖z‖^2 at weights
  have t2 : t^2 = R^2-‖z‖^2 := by linarith
  refine ⟨z,⟨hzR,?_⟩,?_⟩
  · rw [← t2]
    exact pow_le_pow_left₀ (by positivity) tx 2
  · unfold sphereCapGraph
    rw [← t2,Real.sqrt_sq t0,add_comm,dec]

theorem closedBall_subset_projection_sphere (e : F) (e1 : ‖e‖ = 1) {R : ℝ} (R0 : 0 < R) :
    Metric.closedBall (0:H[e]) R ⊆
      (ℝ ∙ e)ᗮ.orthogonalProjection '' Metric.sphere (0:F) R := by
  intro z hz
  let t := Real.sqrt (R^2-‖z‖^2)
  have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have t2 : t^2 = R^2-‖z‖^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hzR 2))
  have ip : ⟪e,(z:F)⟫_ℝ = 0 :=
    ((ℝ ∙ e).mem_orthogonal (z:F)).mp z.property _ (Submodule.mem_span_singleton_self e)
  have orth : ⟪(z:F),t • e⟫_ℝ = 0 := by
    rw [real_inner_smul_right,real_inner_comm e (z:F),ip,mul_zero]
  refine ⟨(z:F)+t • e, ?_,?_⟩
  · rw [Metric.mem_sphere,dist_zero_right]
    have H := norm_add_sq_eq_norm_sq_add_norm_sq_real orth
    rw [norm_smul,e1,mul_one,Real.norm_of_nonneg (show 0 ≤ t from Real.sqrt_nonneg _)] at H
    simp only [← pow_two, t2] at H
    change ‖(z:F)+t • e‖^2 = ‖z‖^2 + (R^2-‖z‖^2) at H
    nlinarith [norm_nonneg ((z:F)+t • e)]
  · rw [map_add,map_smul,Submodule.orthogonalProjection_orthogonalComplement_singleton_eq_zero,
      smul_zero,add_zero,Submodule.orthogonalProjection_mem_subspace_eq_self]

#print axioms sphere_cap_height_lipschitz
#print axioms sphereCapDomain_isCompact
#print axioms sphereCapGraph_lipschitzOn
#print axioms sphere_cap_graph_covers
#print axioms closedBall_subset_projection_sphere
end
end WassersteinHarmonicMapUniqueness
