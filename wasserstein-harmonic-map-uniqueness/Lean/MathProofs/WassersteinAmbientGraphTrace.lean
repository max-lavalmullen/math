import MathProofs.WassersteinVerticalTracePrimitive
import MathProofs.WassersteinGraphShear
import MathProofs.WassersteinEuclideanDirichletGraph

/-! Nonzero inward scalar traces of strongly approximable ambient Sobolev states
in graph coordinates. This does not construct an extension from a Lipschitz domain. -/
open MeasureTheory MeasureTheory.Measure Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem ambient_graph_chart_trace_of_smooth_sequence (a : zeroDirichletGraph (Set.univ : Set E))
    {f : ℕ → E → ℝ} (fs : ∀ n, ContDiff ℝ ∞ (f n)) (fc : ∀ n, HasCompactSupport (f n))
    (lim : Tendsto (fun n ↦ ((smooth_test_l2 (fs n) (fc n)).toLp (f n),
      (smooth_gradient_l2 (fs n) (fc n)).toLp (gradient (f n)))) atTop (𝓝 a.val))
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0) + t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B) :
    ∃ (b : Lp ℝ 2 (μ.restrict B))
      (m : ∀ n, MemLp (fun x ↦ f n (A (x,g x))) 2 (μ.restrict B)),
      Tendsto (fun n ↦ (m n).toLp (fun x ↦ f n (A (x,g x)))) atTop (𝓝 b) ∧
      ∀ᵐ x ∂μ.restrict B,
      let P (s : ℝ) := b x + (∫ t in 0..s, inner ℝ (a.val.2 (A (x,t+g x))) e)
      ContinuousOn P (Ici 0) ∧ P 0 = b x ∧
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici 0), a.val.1 (A (x,t+g x)) = P t := by
  let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  let L : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) e
  have L_inner (y : E) : L y = inner ℝ y e :=
    InnerProductSpace.toDual_apply.trans (real_inner_comm _ _)
  let s (n : ℕ) := ((smooth_test_l2 (fs n) (fc n)).toLp (f n),
    (smooth_gradient_l2 (fs n) (fc n)).toLp (gradient (f n)))
  change Tendsto s atTop (𝓝 a.val) at lim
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
    dsimp only [s]
    exact Lp.toLp_compMeasurePreserving (smooth_test_l2 (fs n) (fc n)) hH
  have gA (n : ℕ) : Lp.compMeasurePreserving H hH (L.compLp (s n).2) = (mG n).toLp (G n) := by
    dsimp only [s]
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
  have fq : ∀ᵐ z ∂ν, Fp z = a.val.1 (H z) :=
    Lp.coeFn_compMeasurePreserving a.val.1 hH
  have gq : ∀ᵐ z ∂ν, Gp z = inner ℝ (a.val.2 (H z)) e := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (L.compLp a.val.2) hH,
      hH.quasiMeasurePreserving.ae (L.coeFn_compLp a.val.2)] with z h₁ h₂
    rw [h₁,Function.comp_apply,h₂,L_inner]
  have mb (n : ℕ) : AEStronglyMeasurable (fun x ↦ F n (x,0)) (μ.restrict B) :=
    (((fs n).continuous.measurable.comp hH.measurable).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  obtain ⟨ma,b,hb⟩ := vertical_trace_exists_L2_limit (by norm_num : 0 < (1:ℝ))
    hB mF mG ff gg mb sm der
  have pr (n : ℕ) (x : X) (hx : x ∈ B) (s : ℝ) (_ : 0 ≤ s) :
      F n (x,s) = F n (x,0) + (∫ t in 0..s, G n (x,t)) := by
    have iu := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (((sm n x hx).differentiable (by simp)) t).hasDerivAt)
      (((sm n x hx).continuous_deriv le_rfl).intervalIntegrable (μ := volume) 0 s)
    have e₀ : (∫ t in 0..s, G n (x,t)) =
        ∫ t in 0..s, deriv (fun t ↦ F n (x,t)) t :=
      intervalIntegral.integral_congr (fun t _ ↦ (der n x hx t).symm)
    rw [e₀,iu]
    ring
  have tr := vertical_primitive_with_trace_of_graph_limit hB mF mG ff gg ma hb pr
  have hμ : μ.restrict B ≤ μ := Measure.restrict_le_self
  have id0 (n : ℕ) : (fun x ↦ F n (x,0)) = fun x ↦ f n (A (x,g x)) := by
    funext x
    simp only [F,H,zero_add]
  refine ⟨b,fun n ↦ id0 n ▸ ma n,?_,?_⟩
  · apply hb.congr
    intro n
    apply MemLp.toLp_congr
    exact Eventually.of_forall (congrFun (id0 n))
  · filter_upwards [tr,ae_mono hμ (ae_ae_of_ae_prod fq),
      ae_mono hμ (ae_ae_of_ae_prod gq)] with x h hf hgx
    obtain ⟨hcont,hid⟩ := h
    have eP : (fun s ↦ ∫ t in 0..s, Gp (x,t)) =
        (fun s ↦ ∫ t in 0..s, inner ℝ (a.val.2 (H (x,t))) e) := by
      funext s
      exact intervalIntegral.integral_congr_ae (hgx.mono fun _ h _ ↦ h)
    change ContinuousOn _ _ ∧ _ = b x ∧ _
    have eC : (fun s ↦ b x + (∫ t in 0..s, Gp (x,t))) =
        (fun s ↦ b x + (∫ t in 0..s, inner ℝ (a.val.2 (H (x,t))) e)) :=
      funext (fun s ↦ congrArg (fun r : ℝ ↦ b x + r) (congrFun eP s))
    rw [eC] at hcont
    refine ⟨hcont,by simp,?_⟩
    filter_upwards [hid,ae_mono Measure.restrict_le_self hf] with t hu ht
    change a.val.1 (H (x,t)) = _
    rw [← ht,hu,congrFun eP t]

theorem ambient_graph_chart_trace (a : zeroDirichletGraph (Set.univ : Set E))
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0) + t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B) :
    ∃! b : Lp ℝ 2 (μ.restrict B), ∀ᵐ x ∂μ.restrict B,
      let P (s : ℝ) := b x + (∫ t in 0..s, inner ℝ (a.val.2 (A (x,t+g x))) e)
      ContinuousOn P (Ici 0) ∧ P 0 = b x ∧
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici 0), a.val.1 (A (x,t+g x)) = P t := by
  obtain ⟨s,hs,lim⟩ := mem_closure_iff_seq_limit.mp (show
    a.val ∈ closure (smoothScalarGradientGraph (Set.univ : Set E) : Set (Lp ℝ 2 ℒ × Lp E 2 ℒ)) from a.property)
  choose f fs fc fΩ fe using hs
  obtain ⟨b,_,_,hb⟩ := ambient_graph_chart_trace_of_smooth_sequence a fs fc
    (lim.congr fe) hA line hg hB
  refine ⟨b,hb,?_⟩
  intro c hc
  apply Lp.ext
  filter_upwards [hc,hb] with x hcx hbx
  rw [← hcx.2.1,← hbx.2.1]
  exact vertical_continuous_trace_unique hcx.1 hbx.1
    (by filter_upwards [hcx.2.2,hbx.2.2] with s ha hb; exact ha.symm.trans hb)

#print axioms ambient_graph_chart_trace_of_smooth_sequence
#print axioms ambient_graph_chart_trace
end
end WassersteinHarmonicMapUniqueness
