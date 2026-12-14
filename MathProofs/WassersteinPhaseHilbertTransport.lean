import MathProofs.WassersteinKineticMinimum
import MathProofs.WassersteinL2Pushforward

/-! Pull the Hilbert weak-field constraints back to a single fixed phase
measure, and push a limiting field forward with no increase in norm. -/
open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ} {ρ ν : Measure (Phase d q)} {S : Phase d q → Phase d q}

def phaseFieldPull (hS : MeasurePreserving S ρ ν) (v : HilbertField ν) : HilbertField ρ :=
  WithLp.toLp 2 (fun k : Fin d × Fin q ↦ velocityPullback hS (v k))

def phaseFieldPush (hS : MeasurePreserving S ρ ν) (v : HilbertField ρ) : HilbertField ν :=
  WithLp.toLp 2 (fun k : Fin d × Fin q ↦ velocityPushforward hS (v k))

theorem phaseFieldPull_inner (hS : MeasurePreserving S ρ ν) (v w : HilbertField ν) :
    inner ℝ (phaseFieldPull hS v) (phaseFieldPull hS w) = inner ℝ v w := by
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact (Lp.compMeasurePreservingₗᵢ ℝ S hS).inner_map_map (v k) (w k)

theorem phaseFieldPull_norm (hS : MeasurePreserving S ρ ν) (v : HilbertField ν) :
    ‖phaseFieldPull hS v‖ = ‖v‖ := by
  have E := phaseFieldPull_inner hS v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at E
  nlinarith [norm_nonneg v,norm_nonneg (phaseFieldPull hS v)]

theorem phaseFieldPush_inner (hS : MeasurePreserving S ρ ν) (v : HilbertField ρ) (w : HilbertField ν) :
    inner ℝ (phaseFieldPush hS v) w = inner ℝ v (phaseFieldPull hS w) := by
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact (velocityPullback hS).adjoint_inner_left (w k) (v k)

theorem phaseFieldPush_norm_sq_le (hS : MeasurePreserving S ρ ν) (v : HilbertField ρ) :
    ‖phaseFieldPush hS v‖^2 ≤ ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun k _ ↦ velocityPushforward_norm_sq_le hS (v k))

def weakTestRepresenter [IsFiniteMeasure ν] {Ω : Set (Coord d)} (t : WeakTest Ω q) :
    HilbertField ν := WithLp.toLp 2 (fun k : Fin d × Fin q ↦
  if k.1 = t.i then
    (directionalTest_memLp ν t.ψ t.smooth t.compact (0,Pi.single k.2 1)).toLp
      (fun z ↦ fderiv ℝ t.ψ z (0,Pi.single k.2 1))
  else 0)

theorem weakTestRepresenter_pairing [IsFiniteMeasure ν] {Ω : Set (Coord d)} (t : WeakTest Ω q)
    (v : HilbertField ν) :
    inner ℝ v (weakTestRepresenter (ν := ν) t) = weakFieldOperator ν t v := by
  unfold weakFieldOperator
  rw [ContinuousLinearMap.sum_apply]
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,ContinuousLinearMap.comp_apply,PiLp.proj_apply]
  classical
  rw [Finset.sum_eq_single t.i]
  · apply Finset.sum_congr rfl
    intro j _
    change inner ℝ (v (t.i,j))
      (ite (t.i=t.i) _ (0 : Lp ℝ 2 ν)) = _
    rw [if_pos rfl]
    unfold directionalTestFunctional
    rw [innerSL_apply]
    exact real_inner_comm _ _
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    change inner ℝ (v (i,j)) (ite (i=t.i) _ (0 : Lp ℝ 2 ν)) = 0
    rw [if_neg hi,inner_zero_right]
  · simp

#print axioms phaseFieldPush_norm_sq_le
#print axioms weakTestRepresenter_pairing
end
end WassersteinHarmonicMapUniqueness
