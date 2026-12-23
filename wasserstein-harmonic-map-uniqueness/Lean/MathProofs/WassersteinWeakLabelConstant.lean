import MathProofs.WassersteinWeakDerivativeMollification

/-! Zero distributional gradient forces a single a.e. constant on a
connected open source. No regularity of the unsmoothed label is assumed. -/
open ContinuousLinearMap Set Filter MeasureTheory
open scoped ContDiff Convolution Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem constant_on_ae_of_good_neighborhoods {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E} (hu : MeasurableSet U) (hc : IsConnected U)
    {g : E → ℝ} {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x)
    (loc : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x∈V ∧ ∃ c : ℝ, ∀ y ∈ V, P y → g y = c) :
    ∃ c : ℝ, ∀ᵐ x ∂μ.restrict U, g x = c := by
  let W (c : ℝ) : Set E := ⋃ V : {V : Set E // IsOpen V ∧ ∀ y ∈ V, P y → g y = c}, V.val
  have op (c : ℝ) : IsOpen (W c) := isOpen_iUnion fun V ↦ V.property.1
  have ev (c : ℝ) {x : E} (hx : x∈W c) (p : P x) : g x=c := by
    obtain ⟨V,hV⟩ := Set.mem_iUnion.mp hx
    exact V.property.2 x hV p
  have dis {c b : ℝ} (hne : c ≠ b) : Disjoint (W c) (W b) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra h
    obtain ⟨x,hx,hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((op c).inter (op b) |>.measure_ne_zero μ (Set.nonempty_iff_ne_empty.mpr h))
      (ae_restrict_of_ae hP)
    exact hne ((ev c hx.1 hp).symm.trans (ev b hx.2 hp))
  have cover (x : E) (hx : x ∈ U) : ∃ c, x∈W c := by
    obtain ⟨V,vo,xv,c,vc⟩ := loc x hx
    exact ⟨c,Set.mem_iUnion.mpr ⟨⟨V,vo,vc⟩,xv⟩⟩
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨c,hcx⟩ := cover x hx
  let other := ⋃ b : {b : ℝ // b ≠ c}, W b.val
  have op' : IsOpen other := isOpen_iUnion fun b ↦ op b.val
  have d' : Disjoint (W c) other := by
    apply Set.disjoint_left.mpr
    intro y hy hv
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hv
    exact Set.disjoint_left.mp (dis (Ne.symm b.property)) hy hb
  have su : U ⊆ W c ∪ other := by
    intro y hy
    obtain ⟨b,hb⟩ := cover y hy
    by_cases q : b = c
    · exact Or.inl (q ▸ hb)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨b,q⟩,hb⟩)
  have hS : U ⊆ W c :=
    hc.isPreconnected.subset_left_of_subset_union (op c) op' d' su ⟨x,hx,hcx⟩
  refine ⟨c,?_⟩
  filter_upwards [ae_restrict_mem (μ:=μ) hu, ae_restrict_of_ae hP] with y hy py
  exact ev c (hS hy) py

theorem weakCoordinateZero_ae_constant {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hc : IsConnected U) {g : (Fin d → ℝ) → ℝ}
    (hg : LocallyIntegrable g volume)
    (hw : ∀ i : Fin d, weakDirectionalDerivative volume U (Pi.single i 1) g (fun _ ↦ 0))
    {φ : ℕ → ContDiffBump (0 : (Fin d → ℝ))}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    {K : ℝ} (hr : ∀ᶠ n in atTop, (φ n).rOut ≤ K*(φ n).rIn) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict U, g x = c := by
  classical
  let E := Fin d → ℝ
  let M (n : ℕ) := mollReal (volume : Measure E) (φ n) g
  let P (x : E) := Tendsto (fun n ↦ M n x) atTop (𝓝 (g x))
  have AP : ∀ᵐ x ∂(volume : Measure E), P x :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hr hg
  apply constant_on_ae_of_good_neighborhoods hU.measurableSet hc AP
  intro x hx
  obtain ⟨r,rp,rU⟩ := Metric.isOpen_iff.mp hU x hx
  let V := Metric.ball x (r/2)
  have xp : x ∈ V := Metric.mem_ball_self (half_pos rp)
  have CL (y : E) (hy : y∈V) (n : ℕ) (hn : (φ n).rOut < r/2) :
      Metric.closedBall y (φ n).rOut ⊆ U := by
    intro z hz
    apply rU
    rw [Metric.mem_ball]
    have a := Metric.mem_ball.mp hy
    have b := Metric.mem_closedBall.mp hz
    linarith only [dist_triangle z y x,a,b,hn]
  have dm (n : ℕ) : Differentiable ℝ (M n) := by
    have md : ContDiff ℝ 1 (M n) :=
      (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (φ n).contDiff_normed hg
    exact md.differentiable le_rfl
  have Z (y : E) (hy : y∈V) (n : ℕ) (hn : (φ n).rOut < r/2) :
      fderiv ℝ (M n) y = 0 := by
    have W (i : Fin d) : fderiv ℝ (M n) y (Pi.single i 1) = 0 := by
      rw [show M n = mollReal volume (φ n) g from rfl,
        weakDirectionalDerivative_mollify (Pi.single i 1) hg (hw i) (φ n) y (CL y hy n hn)]
      simp [mollReal,convolution,lsmul_apply]
    ext a
    have ea : a = ∑ i : Fin d, (a i) • (Pi.single (M:=fun _ : Fin d ↦ ℝ) i 1) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ea]
    simp [W]
  have xz {y : E} (hy : y∈V) {n : ℕ} (hn : (φ n).rOut < r/2) : M n x = M n y := by
    apply (convex_ball x (r/2)).is_const_of_fderivWithin_eq_zero (dm n).differentiableOn ?_ xp hy
    intro z hz
    rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hz) (dm n z)]
    exact Z z hz n hn
  have core {a b : E} (ha : a∈V) (hb : b∈V) (pa : P a) (pb : P b) : g a=g b := by
    apply tendsto_nhds_unique_of_eventuallyEq pa pb
    filter_upwards [hφ.eventually (Iio_mem_nhds (half_pos rp))] with n hn
    exact (xz ha hn).symm.trans (xz hb hn)
  obtain ⟨a,ha,pa⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_ne_zero volume ⟨x,xp⟩) (ae_restrict_of_ae AP)
  exact ⟨V,Metric.isOpen_ball,xp,g a, fun b hb pb ↦ core hb ha pb pa⟩


theorem weakCoordinateZero_ae_constant_of_locallyIntegrable {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hc : IsConnected U)
    {g : (Fin d → ℝ) → ℝ} (hg : LocallyIntegrable g volume)
    (hw : ∀ i : Fin d, weakDirectionalDerivative volume U (Pi.single i 1) g (fun _ ↦ 0)) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict U, g x = c := by
  let φ (n : ℕ) : ContDiffBump (0 : (Fin d → ℝ)) :=
    let r := (1:ℝ)/((n:ℝ)+1)
    have rp : 0 < r := by dsimp [r]; positivity
    ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  have T : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    exact (tendsto_const_nhds (x:=(1:ℝ))).div_atTop H
  have R : ∀ᶠ n in atTop, (φ n).rOut ≤ (2:ℝ)*(φ n).rIn :=
    Eventually.of_forall fun n ↦ by dsimp [φ]; linarith
  exact weakCoordinateZero_ae_constant hU hc hg hw T R

#print axioms constant_on_ae_of_good_neighborhoods
#print axioms weakCoordinateZero_ae_constant_of_locallyIntegrable
end
end WassersteinHarmonicMapUniqueness
