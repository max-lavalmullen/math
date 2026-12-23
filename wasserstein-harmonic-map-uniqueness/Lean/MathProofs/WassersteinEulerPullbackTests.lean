import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-! Uniform jet bounds for pulling a compact test back through each
Euler step. Composition costs a factor per time step, not per mesh site. -/
open Set Function
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_support_pullback_identity_off {f : E → ℝ} (fc : HasCompactSupport f)
    {F : E → E} {S : Set E} (cS : IsCompact S) (idF : ∀ x ∉ S, F x = x) :
    HasCompactSupport (f ∘ F) := by
  apply (cS.union fc).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (cS.isClosed.union fc.isClosed)
  intro x hx
  by_contra hn
  have s : x ∉ S := fun h ↦ hn (Or.inl h)
  have f0 : f x = 0 := by
    by_contra h
    exact hn (Or.inr (subset_closure h))
  exact hx (by simp [idF x s,f0])

theorem euler_map_jets {V : E → E} (Vs : ContDiff ℝ 2 V)
    {h L H : ℝ} (hh : 0 ≤ h) (hL : ∀ x, ‖fderiv ℝ V x‖ ≤ L)
    (hH : ∀ x y, ‖fderiv ℝ V y-fderiv ℝ V x‖ ≤ H*‖y-x‖) :
    let F (x : E) := x+h • V x
    ContDiff ℝ 2 F ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ 1+h*L) ∧
      (∀ x y, ‖F y-F x‖ ≤ (1+h*L)*‖y-x‖) ∧
      (∀ x y, ‖fderiv ℝ F y-fderiv ℝ F x‖ ≤ (h*H)*‖y-x‖) := by
  intro F
  have cs : ContDiff ℝ 2 F := contDiff_id.add (Vs.const_smul h)
  have eq (x : E) : fderiv ℝ F x = ContinuousLinearMap.id ℝ E + h • fderiv ℝ V x :=
    ((hasFDerivAt_id x).add ((Vs.differentiable (by norm_num) x).hasFDerivAt.const_smul h)).fderiv
  have bd (x : E) : ‖fderiv ℝ F x‖ ≤ 1+h*L := by
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le) ?_)
    rw [norm_smul,Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (hL x) hh
  have dl (x y : E) : ‖fderiv ℝ F y-fderiv ℝ F x‖ ≤ (h*H)*‖y-x‖ := by
    rw [eq,eq,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hh,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hH _ _) hh
  refine ⟨cs,bd,fun x y ↦ ?_,dl⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun z _ ↦ cs.differentiable (by norm_num) z) (fun z _ ↦ bd z) convex_univ (mem_univ x) (mem_univ y)

theorem euler_pullback_test_jets {f : E → ℝ} (fs : ContDiff ℝ 2 f)
    {V : E → E} (Vs : ContDiff ℝ 2 V)
    {h A B L H : ℝ} (hh : 0 ≤ h)
    (hA : ∀ x, ‖fderiv ℝ f x‖ ≤ A)
    (hB : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ B*‖y-x‖) (B0 : 0 ≤ B)
    (hL : ∀ x, ‖fderiv ℝ V x‖ ≤ L)
    (hH : ∀ x y, ‖fderiv ℝ V y-fderiv ℝ V x‖ ≤ H*‖y-x‖) :
    let F (x : E) := x+h • V x
    let g := f ∘ F
    ContDiff ℝ 2 g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ A*(1+h*L)) ∧
      ∀ x y, ‖fderiv ℝ g y-fderiv ℝ g x‖ ≤
        (B*(1+h*L)^2 + A*h*H)*‖y-x‖ := by
  intro F g
  obtain ⟨cs,D,FM,FD⟩ := euler_map_jets Vs hh hL hH
  let C := 1+h*L
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (D 0)
  have G (x : E) : fderiv ℝ g x = (fderiv ℝ f (F x)).comp (fderiv ℝ F x) :=
    (((fs.differentiable (by norm_num) (F x)).hasFDerivAt).comp x
      ((cs.differentiable (by norm_num) x).hasFDerivAt)).fderiv
  refine ⟨fs.comp cs,fun x ↦ ?_,fun x y ↦ ?_⟩
  · rw [G]
    exact ((fderiv ℝ f (F x)).opNorm_comp_le _).trans
      (mul_le_mul (hA _) (D x) (norm_nonneg _) A0)
  rw [G,G]
  let fy := fderiv ℝ f (F y)
  let fx := fderiv ℝ f (F x)
  let Dy := fderiv ℝ F y
  let Dx := fderiv ℝ F x
  change ‖fy.comp Dy-fx.comp Dx‖ ≤ _
  have J : fy.comp Dy-fx.comp Dx = (fy-fx).comp Dy+fx.comp (Dy-Dx) := by
    ext v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,map_sub]
    ring
  rw [J]
  have P1 : ‖(fy-fx).comp Dy‖ ≤ B*C^2*‖y-x‖ := by
    have P : ‖fy-fx‖ ≤ B*(C*‖y-x‖) := (hB _ _).trans
      (mul_le_mul_of_nonneg_left (FM x y) B0)
    calc
      _ ≤ ‖fy-fx‖*‖Dy‖ := (fy-fx).opNorm_comp_le _
      _ ≤ (B*(C*‖y-x‖))*C :=
        mul_le_mul P (D y) (norm_nonneg _) (mul_nonneg B0 (mul_nonneg C0 (norm_nonneg _)))
      _ = _ := by ring
  have P2 : ‖fx.comp (Dy-Dx)‖ ≤ A*h*H*‖y-x‖ := by
    calc
      _ ≤ ‖fx‖*‖Dy-Dx‖ := fx.opNorm_comp_le _
      _ ≤ A*((h*H)*‖y-x‖) := mul_le_mul (hA _) (FD x y) (norm_nonneg _) A0
      _ = _ := by ring
  exact ((norm_add_le _ _).trans (add_le_add P1 P2)).trans_eq (by dsimp [C]; ring)

theorem derivative_jet_bound_of_global_lipschitz {f : E → ℝ} {B : ℝ} (B0 : 0 ≤ B)
    (hB : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ B*‖y-x‖) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
  let C : NNReal := ⟨B,B0⟩
  have L : LipschitzWith C (fderiv ℝ f) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [dist_eq_norm] using hB z y
  exact norm_fderiv_le_of_lipschitz ℝ L

#print axioms compact_support_pullback_identity_off
#print axioms euler_map_jets
#print axioms euler_pullback_test_jets
#print axioms derivative_jet_bound_of_global_lipschitz
end
end WassersteinHarmonicMapUniqueness
