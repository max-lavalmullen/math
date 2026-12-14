import MathProofs.WassersteinWeakSmoothMultiplier
import Mathlib.MeasureTheory.Function.L2Space

/-! Local distributional derivative algebra with exact global L²
representatives, for the coordinate proof of boundary H². -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

theorem memLp_bounded_scalar_product {a f : X → ℝ} (ma : AEStronglyMeasurable a μ)
    (mf : MemLp f 2 μ) {M : ℝ} (ha : ∀ x, ‖a x‖ ≤ M) :
    MemLp (fun x => a x*f x) 2 μ :=
  mf.of_le_mul (ma.mul mf.aestronglyMeasurable) (Eventually.of_forall fun x =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)))

theorem weakDerivative_bounded_multiplier {U : Set X} {a f df : X → ℝ}
    {z : X} (as : ContDiff ℝ ∞ a) {M N : ℝ} (aB : ∀ x, ‖a x‖ ≤ M)
    (dB : ∀ x, ‖fderiv ℝ a x z‖ ≤ N) (mf : MemLp f 2 μ) (mg : MemLp df 2 μ)
    (w : weakDirectionalDerivative μ U z f df) :
    MemLp (fun x => a x*f x) 2 μ ∧
    MemLp (fun x => a x*df x + fderiv ℝ a x z*f x) 2 μ ∧
    weakDirectionalDerivative μ U z (fun x => a x*f x)
      (fun x => a x*df x + fderiv ℝ a x z*f x) := by
  have dS : Continuous (fun x => fderiv ℝ a x z) :=
    (as.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ⟨memLp_bounded_scalar_product as.continuous.aestronglyMeasurable mf aB,
    (memLp_bounded_scalar_product as.continuous.aestronglyMeasurable mg aB).add
      (memLp_bounded_scalar_product dS.aestronglyMeasurable mf dB),
    weakDirectionalDerivative_smooth_multiplier (mf.locallyIntegrable (by norm_num))
      (mg.locallyIntegrable (by norm_num)) w as⟩

theorem weakDerivative_memLp_add {U : Set X} {f g p q : X → ℝ} {z : X}
    (mf : MemLp f 2 μ) (mg : MemLp g 2 μ) (mp : MemLp p 2 μ) (mq : MemLp q 2 μ)
    (hf : weakDirectionalDerivative μ U z f p) (hg : weakDirectionalDerivative μ U z g q) :
    weakDirectionalDerivative μ U z (f+g) (p+q) :=
  weakDirectionalDerivative_add_local (mf.locallyIntegrable (by norm_num))
    (mg.locallyIntegrable (by norm_num)) (mp.locallyIntegrable (by norm_num))
    (mq.locallyIntegrable (by norm_num)) hf hg

theorem weakDerivative_neg {U : Set X} {f q : X → ℝ} {z : X}
    (h : weakDirectionalDerivative μ U z f q) :
    weakDirectionalDerivative μ U z (-f) (-q) := by
  intro ψ ps pc pu
  have H := h ψ ps pc pu
  simpa only [Pi.neg_apply,neg_mul,integral_neg,neg_neg] using congrArg Neg.neg H

theorem weakDerivative_congr_ambient_ae {U : Set X} {f g p q : X → ℝ} {z : X}
    (ef : f =ᵐ[μ] g) (ep : p =ᵐ[μ] q)
    (h : weakDirectionalDerivative μ U z f p) :
    weakDirectionalDerivative μ U z g q := by
  intro ψ ps pc pu
  rw [integral_congr_ae (ef.mono fun x e => congrArg (fun u => u * fderiv ℝ ψ x z) e.symm),
    integral_congr_ae (ep.mono fun x e => congrArg (fun u => u * ψ x) e.symm)]
  exact h ψ ps pc pu

theorem weakDerivative_restrict_open_test {U V : Set X} {f p : X → ℝ} {z : X}
    (hUV : U ⊆ V) (h : weakDirectionalDerivative μ V z f p) :
    weakDirectionalDerivative μ U z f p :=
  fun ψ ps pc hu => h ψ ps pc (hu.trans hUV)

theorem weakDerivative_memLp_finset_sum {ι : Type*} (s : Finset ι)
    {U : Set X} {z : X} {f p : ι → X → ℝ}
    (mf : ∀ j ∈ s, MemLp (f j) 2 μ) (mp : ∀ j ∈ s, MemLp (p j) 2 μ)
    (h : ∀ j ∈ s, weakDirectionalDerivative μ U z (f j) (p j)) :
    MemLp (∑ j ∈ s, f j) 2 μ ∧ MemLp (∑ j ∈ s, p j) 2 μ ∧
      weakDirectionalDerivative μ U z (∑ j ∈ s, f j) (∑ j ∈ s, p j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp,by simp,?_⟩
    intro ψ ps pc pu
    simp
  | insert j s hjs ih =>
    have j1 := mf j (Finset.mem_insert_self _ _)
    have j2 := mp j (Finset.mem_insert_self _ _)
    have j3 := h j (Finset.mem_insert_self _ _)
    obtain ⟨s1,s2,s3⟩ := ih (fun k hk => mf k (Finset.mem_insert_of_mem hk))
      (fun k hk => mp k (Finset.mem_insert_of_mem hk)) (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hjs]
    exact ⟨j1.add s1,j2.add s2,weakDerivative_memLp_add j1 s1 j2 s2 j3 s3⟩

#print axioms weakDerivative_bounded_multiplier
#print axioms weakDerivative_memLp_finset_sum
end
end WassersteinHarmonicMapUniqueness
