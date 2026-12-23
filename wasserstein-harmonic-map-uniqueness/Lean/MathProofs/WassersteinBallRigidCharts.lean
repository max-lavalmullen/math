import MathProofs.WassersteinSphereCapGeometry
import MathProofs.WassersteinBoundedLipschitzExtension
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open Set
open scoped Topology InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

theorem vertical_coord_norm_sq (i : Fin (d+1)) (x : X) (t : ℝ) :
    ‖vertical_coord i (x,t)‖^2 = ‖vertical_coord i (x,0)‖^2 + t^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succAbove _ i,
    Fin.sum_univ_succAbove _ i]
  simp [vertical_coord,Fin.insertNth_apply_succAbove,Real.norm_eq_abs,sq_abs,add_comm]

theorem metric_ball_hasRigidLipschitzBoundaryCharts (c : E) {R : ℝ} (R0 : 0 < R) :
    HasRigidLipschitzBoundaryCharts (Metric.ball c R) := by
  apply hasRigidLipschitzBoundaryCharts_of_local
  intro p hp pn
  let i : Fin (d+1) := 0
  let L := (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv
  let J : X →L[ℝ] E := L.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X ℝ)
  have Jx (x : X) : J x = vertical_coord i (x,0) := rfl
  let e : E := EuclideanSpace.single i 1
  have e1 : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  have pR : ‖p-c‖ = R := by
    rw [closure_ball c R0.ne'] at hp
    exact le_antisymm (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hp)
      (le_of_not_gt (fun h ↦ pn (show dist p c < R by simpa only [dist_eq_norm] using h)))
  let v : E := (-R⁻¹) • (p-c)
  have v1 : ‖v‖ = 1 := by
    change ‖(-R⁻¹) • (p-c)‖ = 1
    rw [norm_smul, norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr R0.le),pR,inv_mul_cancel₀ R0.ne']
  let A₀ := (ℝ ∙ (e-v))ᗮ.reflection
  have Ae : A₀ e = v := Submodule.reflection_sub (e1.trans v1.symm)
  let A := sobRigidChart i A₀ c
  have Az (x : X) (t : ℝ) : A (x,t) = A₀ (vertical_coord i (x,t)) + c := rfl
  have Ap : A ((0:X),-R) = p := by
    rw [Az,vertical_coord_line,show vertical_coord i ((0:X),0) = 0 from L.map_zero,
      zero_add,show (EuclideanSpace.single i 1 : E) = e from rfl,map_smul,Ae]
    simp only [v,smul_smul, neg_mul_neg, mul_inv_cancel₀ R0.ne', one_smul,sub_add_cancel]
  have pt : A.symm p = ((0:X),-R) := by rw [← Ap,A.symm_apply_apply]
  let T : Set X := {x | ‖J x‖ < R/2}
  let g (x : X) : ℝ := -Real.sqrt (R^2-‖J x‖^2)
  let W : Set E := {y | (A.symm y).1 ∈ T ∧ (A.symm y).2 < 0}
  have pW : p ∈ W := by
    change (A.symm p).1 ∈ T ∧ (A.symm p).2 < 0
    rw [pt]
    exact ⟨by change ‖J 0‖ < R/2; rw [map_zero,norm_zero]; positivity, neg_neg_of_pos R0⟩
  obtain ⟨_,_,_,lA⟩ := sobRigidChart_lip i A₀ c
  have Wo : IsOpen W :=
    (isOpen_lt (continuous_norm.comp (J.continuous.comp continuous_fst)) continuous_const).preimage
      lA.continuous |>.inter ((isOpen_lt continuous_snd continuous_const).preimage lA.continuous)
  have ht (x : X) (hx : x ∈ T) : (R/2)^2 ≤ R^2 - ‖J x‖^2 := by
    have B : ‖J x‖ ≤ R/2 := (show ‖J x‖ < R/2 from hx).le
    nlinarith [pow_le_pow_left₀ (norm_nonneg (J x)) B 2]
  have sqrtge (x : X) (hx : x ∈ T) :
      R/2 ≤ Real.sqrt (R^2-‖J x‖^2) := Real.le_sqrt_of_sq_le (ht x hx)
  have sq (x : X) (hx : x ∈ T) :
      (Real.sqrt (R^2-‖J x‖^2))^2 = R^2-‖J x‖^2 := Real.sq_sqrt ((sq_nonneg (R/2)).trans (ht x hx))
  have lip : LipschitzOnWith (2 * ‖J‖₊) g T := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have xR : ‖J x‖ ≤ R := le_trans (show ‖J x‖ < R/2 from hx).le (by linarith)
    have yR : ‖J y‖ ≤ R := le_trans (show ‖J y‖ < R/2 from hy).le (by linarith)
    have h := sphere_cap_height_lipschitz R0 (sqrtge x hx) (sqrtge y hy)
      (norm_nonneg (J x)) (norm_nonneg (J y)) xR yR (sq x hx) (sq y hy)
    rw [Real.dist_eq]
    change |(-Real.sqrt (R^2-‖J x‖^2))-(-Real.sqrt (R^2-‖J y‖^2))| ≤ _
    rw [show -Real.sqrt (R^2-‖J x‖^2) - -Real.sqrt (R^2-‖J y‖^2) =
      Real.sqrt (R^2-‖J y‖^2) - Real.sqrt (R^2-‖J x‖^2) by ring,abs_sub_comm]
    refine h.trans ((mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (J x) (J y)) (by norm_num)).trans ?_)
    have Q := J.lipschitz.dist_le_mul x y
    rw [dist_eq_norm] at Q
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc] using
      mul_le_mul_of_nonneg_left Q (by norm_num : 0 ≤ (2:ℝ))
  refine ⟨W,i,A₀,c,g,_,T,pW,Wo,lip,fun y hy ↦ hy.1,?_⟩
  ext y
  change (y ∈ Metric.ball c R ∧ y ∈ W) ↔
    (g (A.symm y).1 < (A.symm y).2 ∧ y ∈ W)
  apply and_congr_left
  intro hy
  let x := (A.symm y).1
  let t := (A.symm y).2
  have yn : ‖y-c‖^2 = ‖J x‖^2 + t^2 := by
    rw [← A.apply_symm_apply y]
    change ‖A (x,t)-c‖^2 = _
    rw [Az,add_sub_cancel_right,A₀.norm_map,vertical_coord_norm_sq,Jx]
  have t0 : t < 0 := hy.2
  have xT : x ∈ T := hy.1
  have h := sq x xT
  have hS : 0 ≤ Real.sqrt (R^2-‖J x‖^2) := Real.sqrt_nonneg _
  change dist y c < R ↔ -Real.sqrt (R^2-‖J x‖^2) < t
  rw [dist_eq_norm]
  constructor
  · intro hlt
    have S := pow_lt_pow_left₀ hlt (norm_nonneg (y-c)) (by norm_num : (2:ℕ) ≠ 0)
    rw [yn] at S
    by_contra! hle
    have Z := pow_le_pow_left₀ hS (show Real.sqrt (R^2-‖J x‖^2) ≤ -t by linarith) 2
    nlinarith
  · intro hlt
    have S := pow_lt_pow_left₀ (show -t < Real.sqrt (R^2-‖J x‖^2) by linarith)
      (by linarith : 0 ≤ -t) (by norm_num : (2:ℕ) ≠ 0)
    by_contra! hle
    have Z := pow_le_pow_left₀ R0.le hle 2
    nlinarith

#print axioms vertical_coord_norm_sq
#print axioms metric_ball_hasRigidLipschitzBoundaryCharts
end
end WassersteinHarmonicMapUniqueness
