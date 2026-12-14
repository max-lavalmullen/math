import MathProofs.WassersteinWeightedSquareTraceLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! When scalar sections converge strongly to the Dirichlet value zero,
a strong tangential derivative trace must vanish on the tested open
part of the boundary. -/
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
variable {I : Type*} {l : Filter I} [NeBot l]

set_option maxHeartbeats 1750000 in
theorem zero_tangential_trace_from_strong_slices {B U : Set X}
    (hB : MeasurableSet B) (oU : IsOpen U) (uB : U ⊆ B)
    (F G : I → Lp ℝ 2 (μ.restrict B)) (a : Lp ℝ 2 (μ.restrict B)) (z : X)
    (zero : Tendsto F l (𝓝 0)) (trace : Tendsto G l (𝓝 a))
    (ibp : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ᶠ t in l, (∫ x, G t x * ψ x ∂(μ.restrict B)) =
        -(∫ x, F t x * fderiv ℝ ψ x z ∂(μ.restrict B))) :
    (⇑a) =ᵐ[μ.restrict U] 0 := by
  let a0 := B.indicator (⇑a)
  have aI : LocallyIntegrable a0 μ :=
    ((memLp_indicator_iff_restrict hB).mpr (Lp.memLp a)).locallyIntegrable (by norm_num)
  have eq : ∀ᵐ x ∂μ, x ∈ U → a0 x = 0 := by
    apply oU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (aI.locallyIntegrableOn U)
    intro ψ ps pc pU
    let dψ (x : X) := fderiv ℝ ψ x z
    have dm : MemLp dψ 2 (μ.restrict B) :=
      (((ps.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (pc.fderiv_apply ℝ z) : MemLp dψ 2 μ).mono_measure Measure.restrict_le_self
    have pm : MemLp ψ 2 (μ.restrict B) :=
      (ps.continuous.memLp_of_hasCompactSupport pc : MemLp ψ 2 μ).mono_measure Measure.restrict_le_self
    let P := pm.toLp ψ
    let D := dm.toLp dψ
    have A (b : Lp ℝ 2 (μ.restrict B)) :
        inner ℝ b P = ∫ x, b x*ψ x ∂(μ.restrict B) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [pm.coeFn_toLp] with x hx
      change P x = _ at hx
      rw [hx,RCLike.inner_apply,mul_comm]; simp
    have J (b : Lp ℝ 2 (μ.restrict B)) :
        inner ℝ b D = ∫ x, b x*dψ x ∂(μ.restrict B) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [dm.coeFn_toLp] with x hx
      change D x = _ at hx
      rw [hx,RCLike.inner_apply,mul_comm]; simp
    have q := trace.inner (𝕜 := ℝ) (tendsto_const_nhds (x := P))
    have p := (zero.inner (𝕜 := ℝ) (tendsto_const_nhds (x := D))).neg
    rw [inner_zero_left,neg_zero] at p
    have ev : (fun t => inner ℝ (G t) P) =ᶠ[l] (fun t => -inner ℝ (F t) D) := by
      filter_upwards [ibp ψ ps pc pU] with t ht
      rw [A,J]
      exact ht
    have hh : inner ℝ a P = 0 := tendsto_nhds_unique q (p.congr' ev.symm)
    calc
      (∫ x, ψ x • a0 x ∂μ) = ∫ x, B.indicator (fun x => a x*ψ x) x ∂μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        by_cases hx : x ∈ B <;> simp [a0,hx,mul_comm]
      _ = _ := (integral_indicator hB).trans ((A a).symm.trans hh)
  filter_upwards [(ae_restrict_iff' oU.measurableSet).mpr eq,ae_restrict_mem oU.measurableSet]
    with x hx hU
  exact (indicator_of_mem (uB hU) (⇑a)).symm.trans hx

#print axioms zero_tangential_trace_from_strong_slices
end
end WassersteinHarmonicMapUniqueness
