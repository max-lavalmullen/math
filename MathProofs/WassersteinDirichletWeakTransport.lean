import MathProofs.WassersteinDirichletChartPullback
import MathProofs.WassersteinZeroDirichletSupport
import MathProofs.WassersteinHarmonicLiftTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Variational transport covers the entire Dirichlet Sobolev closure, and
therefore tests approaching the flat boundary. No classical boundary
derivatives or regularity of the test are required. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem chartFiber_cancel (C : E ≃ₜ E) (cs : ContDiff ℝ ∞ (C : E → E))
    (is : ContDiff ℝ ∞ (C.symm : E → E)) (x v : E) :
    chartFiber C.symm (C x) (chartFiber C x v) = v := by
  have f : (C : E → E) ∘ (C.symm : E → E) = _root_.id := by
    funext y
    exact C.apply_symm_apply y
  have h := fderiv_comp (C x) (cs.differentiable (by simp) (C.symm (C x)))
    (is.differentiable (by simp) (C x))
  rw [f,C.symm_apply_apply,fderiv_id] at h
  apply ext_inner_right ℝ
  intro w
  rw [chartFiber,adjoint_inner_left,chartFiber,adjoint_inner_left]
  exact congrArg (fun L : E →L[ℝ] E => inner ℝ v (L w)) h.symm

theorem weakDirichlet_chart_all_tests (C : E ≃ₜ E) (cs : ContDiff ℝ ∞ (C : E → E))
    (is : ContDiff ℝ ∞ (C.symm : E → E))
    (cm : MeasurePreserving C ℒ ℒ) {B B' : ℝ}
    (b : ∀ x, ‖fderiv ℝ C x‖ ≤ B) (b' : ∀ x, ‖fderiv ℝ C.symm x‖ ≤ B')
    {Ω Q D : Set E} (hQ : MeasurableSet Q) (hD : MeasurableSet D)
    (loc : D ⊆ C ⁻¹' (Ω \ Q)) (u : zeroDirichletGraph Ω)
    (weak : ∀ t : zeroDirichletGraph Ω, (⇑t.val.1) =ᵐ[(ℒ).restrict Q] 0 →
      inner ℝ u.val.2 t.val.2 = 0) :
    ∃ v : zeroDirichletGraph (C ⁻¹' Ω),
      ⇑v.val.1 =ᵐ[ℒ] (fun x => u.val.1 (C x)) ∧
      ⇑v.val.2 =ᵐ[ℒ] (fun x => chartFiber C x (u.val.2 (C x))) ∧
      ∀ t : zeroDirichletGraph D,
        ∫ x, inner ℝ (chartFiber C.symm (C x) (v.val.2 x))
          (chartFiber C.symm (C x) (t.val.2 x)) ∂ℒ = 0 := by
  let v : zeroDirichletGraph (C ⁻¹' Ω) :=
    ⟨chartGraphPull C cs cm b u.val,chartGraphPull_zeroDirichlet C cs cm b u⟩
  have vg := chartGraphPull_gradient_ae C cs cm b u.val
  refine ⟨v,chartGraphPull_scalar_ae C cs cm b u.val,vg,?_⟩
  intro t
  have im : MeasurePreserving C.symm ℒ ℒ :=
    MeasurePreserving.symm C.toMeasurableEquiv cm
  have incl : C.symm ⁻¹' D ⊆ Ω := by
    intro x hx
    have e := loc hx
    change C (C.symm x) ∈ Ω \ Q at e
    rw [C.apply_symm_apply] at e
    exact e.1
  let w : zeroDirichletGraph Ω :=
    ⟨chartGraphPull C.symm is im b' t.val,
      zeroDirichletGraph_mono incl (chartGraphPull_zeroDirichlet C.symm is im b' t)⟩
  have wzero : (⇑w.val.1) =ᵐ[(ℒ).restrict Q] 0 := by
    have tz : ∀ᵐ z ∂ℒ, z ∉ D → t.val.1 z = 0 :=
      (ae_restrict_iff' hD.compl).mp (zeroDirichletGraph_zero_outside hD t).1
    filter_upwards [ae_mono Measure.restrict_le_self
      (chartGraphPull_scalar_ae C.symm is im b' t.val),
      ae_mono Measure.restrict_le_self (im.quasiMeasurePreserving.ae tz),
      ae_restrict_mem hQ] with x hx hy hqx
    have hnot : C.symm x ∉ D := by
      intro hh
      have e := loc hh
      change C (C.symm x) ∈ Ω \ Q at e
      rw [C.apply_symm_apply] at e
      exact e.2 hqx
    exact hx.trans (hy hnot)
  have eq := weak w wzero
  rw [L2.inner_def] at eq
  have eq' : (∫ x, inner ℝ (u.val.2 (C x)) (w.val.2 (C x)) ∂ℒ) = 0 :=
    (cm.integral_comp C.toMeasurableEquiv.measurableEmbedding
      (fun x : E => inner ℝ (u.val.2 x) (w.val.2 x))).trans eq
  rw [← eq']
  apply integral_congr_ae
  filter_upwards [vg,cm.quasiMeasurePreserving.ae (chartGraphPull_gradient_ae C.symm is im b' t.val)]
    with x hv hw
  change v.val.2 x = chartFiber C x (u.val.2 (C x)) at hv
  change w.val.2 (C x) = chartFiber C.symm (C x) (t.val.2 (C.symm (C x))) at hw
  rw [hv,chartFiber_cancel C cs is,hw,C.symm_apply_apply]

#print axioms weakDirichlet_chart_all_tests
end
end WassersteinHarmonicMapUniqueness
