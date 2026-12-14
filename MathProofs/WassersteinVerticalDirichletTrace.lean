import MathProofs.WassersteinVerticalProduct
import MathProofs.WassersteinVerticalPrimitive
import MathProofs.WassersteinGraphShear
import MathProofs.WassersteinEuclideanDirichletGraph

/-! An actual zero-Dirichlet Sobolev state has vanishing averaged
L² inward trace on any product graph chart with its vertical coordinate
carried to a fixed Euclidean direction. -/
open MeasureTheory MeasureTheory.Measure Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem dirichlet_graph_chart_zero_trace {Ω : Set E} (a : zeroDirichletGraph Ω)
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0) + t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B)
    (bd : ∀ x ∈ B, A (x,g x) ∉ Ω) {T : ℝ} (hT : 0 ≤ T) :
    ((∫ z in B ×ˢ Ioc 0 T, (a.val.1 (A (z.1,z.2+g z.1)))^2 ∂ν) ≤
      T^2 * (∫ z in B ×ˢ Ioc 0 T, (inner ℝ (a.val.2 (A (z.1,z.2+g z.1))) e)^2 ∂ν)) ∧
    (∀ᵐ x ∂μ.restrict B,
      let P (s : ℝ) := ∫ t in 0..s, inner ℝ (a.val.2 (A (x,t+g x))) e
      ContinuousOn P (Ici 0) ∧ P 0 = 0 ∧
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici 0), a.val.1 (A (x,t+g x)) = P t) := by
  let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  let L : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) e
  have L_inner (y : E) : L y = inner ℝ y e :=
    InnerProductSpace.toDual_apply.trans (real_inner_comm _ _)
  obtain ⟨s,hs,lim⟩ := mem_closure_iff_seq_limit.mp (show
    a.val ∈ closure (smoothScalarGradientGraph Ω : Set (Lp ℝ 2 ℒ × Lp E 2 ℒ)) from a.property)
  choose f fs fc fΩ fe using hs
  let F (n : ℕ) (z : X × ℝ) := f n (H z)
  let G (n : ℕ) (z : X × ℝ) := L (gradient (f n) (H z))
  have mF (n : ℕ) : MemLp (F n) 2 ν :=
    (smooth_test_l2 (fs n) (fc n)).comp_measurePreserving hH
  have mG (n : ℕ) : MemLp (G n) 2 ν :=
    (L.comp_memLp' (smooth_gradient_l2 (fs n) (fc n))).comp_measurePreserving hH
  let Fp := Lp.compMeasurePreserving H hH (a.val.1)
  let Gp := Lp.compMeasurePreserving H hH (L.compLp a.val.2)
  have lim1 : Tendsto (fun n ↦ (s n).1) atTop (𝓝 a.val.1) :=
    continuous_fst.continuousAt.tendsto.comp lim
  have lim2 : Tendsto (fun n ↦ (s n).2) atTop (𝓝 a.val.2) :=
    continuous_snd.continuousAt.tendsto.comp lim
  have iso : Isometry (Lp.compMeasurePreserving H hH : Lp ℝ 2 ℒ → Lp ℝ 2 ν) :=
    Lp.isometry_compMeasurePreserving hH
  have lf := iso.continuous.continuousAt.tendsto.comp lim1
  have lg := iso.continuous.continuousAt.tendsto.comp
    ((L.compLpL 2 ℒ).continuous.continuousAt.tendsto.comp lim2)
  have fA (n : ℕ) : Lp.compMeasurePreserving H hH (s n).1 = (mF n).toLp (F n) := by
    rw [fe n]
    exact Lp.toLp_compMeasurePreserving (smooth_test_l2 (fs n) (fc n)) hH
  have gA (n : ℕ) : Lp.compMeasurePreserving H hH (L.compLp (s n).2) = (mG n).toLp (G n) := by
    rw [fe n]
    have aux : L.compLp ((smooth_gradient_l2 (fs n) (fc n)).toLp (gradient (f n))) =
        (L.comp_memLp' (smooth_gradient_l2 (fs n) (fc n))).toLp (L ∘ gradient (f n)) := by
      apply Lp.ext
      filter_upwards [L.coeFn_compLp ((smooth_gradient_l2 (fs n) (fc n)).toLp (gradient (f n))),
        (smooth_gradient_l2 (fs n) (fc n)).coeFn_toLp,
        (L.comp_memLp' (smooth_gradient_l2 (fs n) (fc n))).coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁,h₂,h₃]
      rfl
    rw [show L.compLp ((smooth_gradient_l2 (fs n) (fc n)).toLp (gradient (f n))) = _ from aux]
    exact Lp.toLp_compMeasurePreserving _ hH
  have ff : Tendsto (fun n ↦ (mF n).toLp (F n)) atTop (𝓝 Fp) := by
    simpa only [Function.comp_def,fA] using lf
  have gg : Tendsto (fun n ↦ (mG n).toLp (G n)) atTop (𝓝 Gp) := by
    change Tendsto (fun n ↦ Lp.compMeasurePreserving H hH (L.compLp (s n).2)) atTop (𝓝 Gp) at lg
    simpa only [gA] using lg
  have lineH (x : X) (t : ℝ) : H (x,t) = A (x,0) + (t+g x) • e := line x (t+g x)
  have sm (n : ℕ) (x : X) (_ : x ∈ B) : ContDiff ℝ 1 (fun t ↦ F n (x,t)) := by
    simp only [F,lineH]
    exact ((fs n).of_le (by simp)).comp (contDiff_const.add
      ((contDiff_id.add contDiff_const).smul contDiff_const))
  have ze (n : ℕ) (x : X) (hx : x ∈ B) : F n (x,0) = 0 := by
    change f n (A (x,0+g x)) = 0
    rw [zero_add]
    by_contra ne
    exact bd x hx (fΩ n (subset_tsupport _ ne))
  have der (n : ℕ) (x : X) (_ : x ∈ B) (t : ℝ) :
      deriv (fun s ↦ F n (x,s)) t = G n (x,t) := by
    let D (s : ℝ) := A (x,0) + (s+g x) • e
    have dD : HasDerivAt D e t := by
      simpa only [D,one_smul] using (((hasDerivAt_id t).add_const (g x)).smul_const e).const_add (A (x,0))
    have HD : H (x,t) = D t := lineH x t
    have deq : (fun s ↦ F n (x,s)) = f n ∘ D := funext (fun y ↦ congrArg (f n) (lineH x y))
    rw [deq, (((fs n).differentiable (by simp) (D t)).hasFDerivAt.comp_hasDerivAt t dD).deriv]
    change fderiv ℝ (f n) (D t) e = L (gradient (f n) (H (x,t)))
    rw [← HD, L_inner,gradient_inner_eq_fderiv]
  have Q := vertical_strip_L2_closure hT hB mF mG ff gg sm ze der
  have fq : ∀ᵐ z ∂ν, Fp z = a.val.1 (H z) :=
    Lp.coeFn_compMeasurePreserving a.val.1 hH
  have gq : ∀ᵐ z ∂ν, Gp z = inner ℝ (a.val.2 (H z)) e := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (L.compLp a.val.2) hH,
      hH.quasiMeasurePreserving.ae (L.coeFn_compLp a.val.2)] with z h₁ h₂
    rw [h₁,Function.comp_apply,h₂,L_inner]
  have fq' : ∀ᵐ z ∂((ν).restrict (B ×ˢ Ioc 0 T)), Fp z = a.val.1 (H z) :=
    ae_mono Measure.restrict_le_self fq
  have gq' : ∀ᵐ z ∂((ν).restrict (B ×ˢ Ioc 0 T)), Gp z = inner ℝ (a.val.2 (H z)) e :=
    ae_mono Measure.restrict_le_self gq
  rw [integral_congr_ae (fq'.mono (fun _ h ↦ congrArg (· ^ (2:ℕ)) h)),
    integral_congr_ae (gq'.mono (fun _ h ↦ congrArg (· ^ (2:ℕ)) h))] at Q
  refine ⟨Q,?_⟩
  have pr (n : ℕ) (x : X) (hx : x ∈ B) (s : ℝ) (_ : 0 ≤ s) :
      F n (x,s) = ∫ t in 0..s, G n (x,t) := by
    have iu := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (((sm n x hx).differentiable (by simp)) t).hasDerivAt)
      (((sm n x hx).continuous_deriv le_rfl).intervalIntegrable (μ := volume) 0 s)
    rw [ze n x hx,sub_zero] at iu
    rw [← iu]
    exact intervalIntegral.integral_congr (fun t _ ↦ der n x hx t)
  have tr := vertical_zero_primitive_of_graph_limit hB mF mG ff gg pr
  apply (ae_restrict_iff' hB).2
  filter_upwards [(ae_restrict_iff' hB).1 tr,ae_ae_of_ae_prod fq,ae_ae_of_ae_prod gq] with x h hf hg hx
  obtain ⟨hcont,hid⟩ := h hx
  have eP : (fun s ↦ ∫ t in 0..s, Gp (x,t)) =
      (fun s ↦ ∫ t in 0..s, inner ℝ (a.val.2 (H (x,t))) e) := by
    funext s
    exact intervalIntegral.integral_congr_ae (hg.mono fun _ h _ ↦ h)
  change ContinuousOn _ _ ∧ _ = 0 ∧ _
  rw [eP] at hcont
  refine ⟨hcont,by simp,?_⟩
  filter_upwards [hid,ae_mono Measure.restrict_le_self hf] with t hu ht
  change a.val.1 (H (x,t)) = _
  rw [← ht,hu]
  exact congrFun eP t

#print axioms dirichlet_graph_chart_zero_trace
end
end WassersteinHarmonicMapUniqueness
