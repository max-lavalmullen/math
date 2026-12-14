import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! Multiplication by an essentially uniformly bounded measurable field of
linear operators is a continuous linear operator on the exact L² spaces. -/
open MeasureTheory Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z U V : Type*} [MeasurableSpace Z] {μ : Measure Z}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem bounded_fiber_memLp (A : Z → U →L[ℝ] V)
    (am : ∀ f : Lp U 2 μ, AEStronglyMeasurable (fun z => A z (f z)) μ)
    {B : ℝ} (bound : ∀ z u, ‖A z u‖ ≤ B * ‖u‖) (f : Lp U 2 μ) :
    MemLp (fun z => A z (f z)) 2 μ :=
  (Lp.memLp f).of_le_mul (am f) (Eventually.of_forall fun z => bound z (f z))

def boundedFiberLp (A : Z → U →L[ℝ] V)
    (am : ∀ f : Lp U 2 μ, AEStronglyMeasurable (fun z => A z (f z)) μ)
    {B : ℝ} (bound : ∀ z u, ‖A z u‖ ≤ B * ‖u‖) :
    Lp U 2 μ →L[ℝ] Lp V 2 μ := by
  let F (f : Lp U 2 μ) : Lp V 2 μ := (bounded_fiber_memLp A am bound f).toLp _
  have Q (f : Lp U 2 μ) : ⇑(F f) =ᵐ[μ] (fun z => A z (f z)) :=
    (bounded_fiber_memLp A am bound f).coeFn_toLp
  let T : Lp U 2 μ →ₗ[ℝ] Lp V 2 μ :=
    { toFun := F
      map_add' := fun f h => by
        apply Lp.ext
        filter_upwards [Q (f+h),Q f,Q h,Lp.coeFn_add f h,Lp.coeFn_add (F f) (F h)]
          with x h0 hf hh h1 h2
        simp only [h0,h1,h2,Pi.add_apply,map_add,hf,hh]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [Q (c • f),Q f,Lp.coeFn_smul c f,Lp.coeFn_smul c (F f)]
          with x h0 hf h1 h2
        simp only [RingHom.id_apply,h0,h1,h2,Pi.smul_apply,map_smul,hf] }
  exact T.mkContinuous B fun f =>
    Lp.norm_le_mul_norm_of_ae_le_mul
      ((Q f).mono fun x hx => by change ‖F f x‖ ≤ _; rw [hx]; exact bound x (f x))

theorem boundedFiberLp_coe (A : Z → U →L[ℝ] V)
    (am : ∀ f : Lp U 2 μ, AEStronglyMeasurable (fun z => A z (f z)) μ)
    {B : ℝ} (bound : ∀ z u, ‖A z u‖ ≤ B * ‖u‖) (f : Lp U 2 μ) :
    ⇑(boundedFiberLp A am bound f) =ᵐ[μ] (fun z => A z (f z)) :=
  (bounded_fiber_memLp A am bound f).coeFn_toLp

#print axioms boundedFiberLp_coe
end
end WassersteinHarmonicMapUniqueness
