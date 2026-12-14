import MathProofs.WassersteinTimeAverageAction

/-! The integral primitive of an L¹ flux satisfies the weak time test.
Fubini proves the integration by parts directly for nonsmooth fluxes. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem weak_time_test_of_integral_primitive {s : ℝ} (hs : 0 < s)
    {M F ψ : ℝ → ℝ} {m₀ : ℝ}
    (iF : IntegrableOn F (Ioc 0 s)) (ψc : ContDiff ℝ 1 ψ)
    (ψ0 : ψ 0 = 0) (ψs : ψ s = 0)
    (rep : ∀ t ∈ Icc 0 s, M t = m₀ + ∫ u in 0..t, F u) :
    (∫ t in Ioc 0 s, M t * deriv ψ t) = -(∫ t in Ioc 0 s, F t * ψ t) := by
  let J := Ioc (0:ℝ) s
  let μ : Measure ℝ := volume.restrict J
  let D := deriv ψ
  let C : Set (ℝ×ℝ) := {p | p.2 ≤ p.1}
  let H (t u : ℝ) := C.indicator (fun p ↦ D p.1 * F p.2) (t,u)
  have cd : Continuous D := ψc.continuous_deriv le_rfl
  have iD : Integrable D μ := cd.integrableOn_Icc.mono_set (fun _ h ↦ ⟨h.1.le,h.2⟩)
  have mC : MeasurableSet C := (isClosed_le continuous_snd continuous_fst).measurableSet
  have iH : Integrable (Function.uncurry H) (μ.prod μ) :=
    (iD.mul_prod iF).indicator mC
  have Lt : ∀ᵐ t ∂μ, (∫ u, H t u ∂μ) = D t * ∫ u in 0..t, F u := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet J)] with t ht
    have eq : H t = (Iic t).indicator (fun u ↦ D t * F u) := by
      funext u
      by_cases h : u ≤ t <;> simp [H,C,h]
    rw [eq,integral_indicator measurableSet_Iic,integral_const_mul,intervalIntegral.integral_of_le ht.1.le]
    congr 1
    change (∫ u, F u ∂((volume : Measure ℝ).restrict J).restrict (Iic t)) = _
    rw [Measure.restrict_restrict measurableSet_Iic]
    have eqset : Iic t ∩ J = Ioc 0 t := Set.ext (fun u ↦
      ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,⟨h.1,h.2.trans ht.2⟩⟩⟩)
    rw [eqset]
  have Ru : ∀ᵐ u ∂μ, (∫ t, H t u ∂μ) = -(F u * ψ u) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet J)] with u hu
    have eq : (fun t ↦ H t u) = (Ici u).indicator (fun t ↦ D t * F u) := by
      funext t
      by_cases h : u ≤ t <;> simp [H,C,h]
    rw [eq,integral_indicator measurableSet_Ici,integral_mul_const]
    have intD : (∫ t in Ici u, D t ∂μ) = -ψ u := by
      change (∫ t, D t ∂((volume : Measure ℝ).restrict J).restrict (Ici u)) = _
      rw [Measure.restrict_restrict measurableSet_Ici]
      have eqset : Ici u ∩ J = Icc u s := by
        ext t
        exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,⟨hu.1.trans_le h.1,h.2⟩⟩⟩
      rw [eqset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2]
      have h : (∫ t in u..s, D t) = ψ s - ψ u :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun _ _ ↦ (ψc.differentiable (by simp) _).hasDerivAt)
          (cd.intervalIntegrable _ _)
      rw [h,ψs,zero_sub]
    rw [intD]
    ring
  have eqAD : ∀ᵐ t ∂μ, M t * D t = m₀ * D t + ∫ u, H t u ∂μ := by
    filter_upwards [Lt,ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet J)] with t h ht
    rw [h,rep t ⟨ht.1.le,ht.2⟩]
    ring
  have Dzero : (∫ t, D t ∂μ) = 0 := by
    change (∫ t in Ioc 0 s, D t) = 0
    rw [← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun _ _ ↦ (ψc.differentiable (by simp) _).hasDerivAt) (cd.intervalIntegrable _ _),
      ψs,ψ0,sub_self]
  change (∫ t, M t * D t ∂μ) = -(∫ t, F t * ψ t ∂μ)
  calc
    _ = ∫ t, (m₀ * D t + ∫ u, H t u ∂μ) ∂μ := integral_congr_ae eqAD
    _ = (∫ t, m₀*D t ∂μ) + ∫ t, ∫ u, H t u ∂μ ∂μ :=
      integral_add (iD.const_mul m₀) iH.integral_prod_left
    _ = ∫ u, ∫ t, H t u ∂μ ∂μ := by
      rw [integral_const_mul,Dzero,mul_zero,zero_add,integral_integral_swap iH]
    _ = _ := by rw [← integral_neg]; exact integral_congr_ae Ru

#print axioms weak_time_test_of_integral_primitive
end
end WassersteinHarmonicMapUniqueness
