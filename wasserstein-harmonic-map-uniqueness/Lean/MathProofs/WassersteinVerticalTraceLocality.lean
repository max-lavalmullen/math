import MathProofs.WassersteinVerticalTracePrimitive
import Mathlib.Topology.Order.Lattice

/-! The trace depends only on the scalar state on an arbitrarily
short inward strip, not on the chosen ambient extension. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem vertical_continuous_trace_local {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (he : f =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 T)] g) :
    f 0 = g 0 := by
  have h₁ : f =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] g := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact he
  apply eqOn_of_ae_eq h₁ hf hg _ ⟨le_rfl,hT.le⟩
  rw [interior_Icc,closure_Ioo hT.ne]

theorem vertical_continuous_trace_order {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (he : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), f t ≤ g t) :
    f 0 ≤ g 0 := by
  have H : (fun t ↦ max (f t) (g t)) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 T)] g :=
    he.mono fun _ h ↦ max_eq_right h
  have eq := vertical_continuous_trace_local hT (hf.sup' hg) hg H
  exact (le_max_left _ _).trans_eq eq

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem inward_trace_locality {B : Set X} {T : ℝ} (hT : 0 < T)
    {f g : X × ℝ → ℝ}
    (he : f =ᵐ[(μ.prod (volume : Measure ℝ)).restrict (B ×ˢ Ioc 0 T)] g)
    {F G : X → ℝ → ℝ} {b c : Lp ℝ 2 (μ.restrict B)}
    (hf : ∀ᵐ x ∂μ.restrict B, ContinuousOn (F x) (Ici 0) ∧ F x 0 = b x ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici 0), F x t = f (x,t))
    (hg : ∀ᵐ x ∂μ.restrict B, ContinuousOn (G x) (Ici 0) ∧ G x 0 = c x ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici 0), G x t = g (x,t)) :
    b = c := by
  rw [← Measure.prod_restrict] at he
  have eh := ae_ae_of_ae_prod he
  apply Lp.ext
  filter_upwards [hf,hg,eh] with x ⟨cf,bx,fe⟩ ⟨cg,cx,ge⟩ ex
  have sub₁ : Ioc 0 T ⊆ Ici (0:ℝ) := fun _ h ↦ h.1.le
  have sub₂ : Icc 0 T ⊆ Ici (0:ℝ) := fun _ h ↦ h.1
  have eq : F x =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 T)] G x := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ sub₁) fe,
      ae_mono (Measure.restrict_mono_set _ sub₁) ge,ex] with t f₀ g₀ e₀
    exact f₀.trans (e₀.trans g₀.symm)
  rw [← bx,← cx]
  exact vertical_continuous_trace_local hT (cf.mono sub₂) (cg.mono sub₂) eq

#print axioms vertical_continuous_trace_local
#print axioms vertical_continuous_trace_order
#print axioms inward_trace_locality
end
end WassersteinHarmonicMapUniqueness
