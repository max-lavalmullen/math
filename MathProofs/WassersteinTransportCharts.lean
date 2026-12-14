import MathProofs.WassersteinInverseChart

/-! A finite regular AC transport chart yields the exact change of
density for the underlying transport map, not merely the parametrization. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsAddHaarMeasure m]
  {ρ : Measure E} [IsFiniteMeasure ρ] [InnerRegularCompactLTTop ρ]

theorem chart_transport_density
    {X Y T : E → E} {s : Set E} {A B : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hρ : ∀ᵐ z ∂ρ, z ∈ s)
    (mX : Measurable X) (mT : Measurable T)
    (ac : ρ.map X ≪ m) (iX : InjOn X s) (iY : InjOn Y s)
    (eq : ∀ z ∈ s, T (X z) = Y z)
    (dX : ∀ z ∈ s, HasFDerivWithinAt X (A z) s z ∧ (A z).det ≠ 0)
    (dY : ∀ z ∈ s, HasFDerivWithinAt Y (B z) s z ∧ (B z).det ≠ 0) :
    ∃ (S : ℕ → Set E) (D : E → E →L[ℝ] E),
      (∀ i, IsCompact (S i)) ∧ (∀ᵐ x ∂ρ.map X, x ∈ ⋃ i, S i) ∧ InjOn T (⋃ i, S i) ∧
      (∀ i, ∀ x ∈ S i, HasFDerivWithinAt T (D x) (S i) x ∧ (D x).det ≠ 0) ∧
      ((ρ.map X).map T ≪ m) ∧
      (∀ᵐ x ∂ρ.map X, ((ρ.map X).map T).rnDeriv m (T x) *
        ENNReal.ofReal |(D x).det| = (ρ.map X).rnDeriv m x) := by
  classical
  obtain ⟨K,cK,kS,aK⟩ := finite_measure_ae_compact_cover ρ hs hρ
  let S (n : ℕ) := X '' K n
  let g := Function.invFunOn X s
  let D (x : E) : E →L[ℝ] E := if h : (A (g x)).det ≠ 0 then
      (B (g x)).comp (((A (g x)).toContinuousLinearEquivOfDetNeZero h).symm : E →L[ℝ] E) else 0
  have dg {z : E} (hz : z ∈ s) : g (X z) = z := iX.leftInvOn_invFunOn hz
  have DD {z : E} (hz : z ∈ s) :
      D (X z) = (B z).comp (((A z).toContinuousLinearEquivOfDetNeZero (dX z hz).2).symm : E →L[ℝ] E) := by
    simp only [D,dg hz,dif_pos (dX z hz).2]
  have gX : ContinuousOn X s := fun z hz ↦ (dX z hz).1.differentiableWithinAt.continuousWithinAt
  have cS (i : ℕ) : IsCompact (S i) := (cK i).image_of_continuousOn (gX.mono (kS i))
  have aS : ∀ᵐ x ∂ρ.map X, x ∈ ⋃ i, S i := by
    apply (ae_map_iff mX.aemeasurable (show MeasurableSet (⋃ i, S i) from
      MeasurableSet.iUnion (fun i ↦ (cS i).measurableSet))).2
    filter_upwards [aK] with z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨n,mem_image_of_mem _ hn⟩
  have inj : InjOn T (⋃ i, S i) := by
    intro x hx y hy e
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j,w,hw,rfl⟩ := mem_iUnion.mp hy
    rw [eq z (kS i hz),eq w (kS j hw)] at e
    exact congrArg X (iY (kS i hz) (kS j hw) e)
  have charts (i : ℕ) : ∀ x ∈ S i, HasFDerivWithinAt T (D x) (S i) x ∧ (D x).det ≠ 0 := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' := kS i hz
    have p := dX z hz'
    have q := dY z hz'
    rw [DD hz']
    refine ⟨transport_derivative_on_inverse_chart (cK i) (gX.mono (kS i)) (iX.mono (kS i))
      (fun x hx ↦ eq x (kS i hx)) hz (p.1.mono (kS i)) (q.1.mono (kS i)) p.2,?_⟩
    let L := (A z).toContinuousLinearEquivOfDetNeZero p.2
    change ((B z).comp (L.symm : E →L[ℝ] E)).det ≠ 0
    change LinearMap.det ((B z : E →ₗ[ℝ] E).comp (L.symm.toLinearEquiv : E →ₗ[ℝ] E)) ≠ 0
    rw [LinearMap.det_comp]
    exact mul_ne_zero q.2 L.symm.toLinearEquiv.isUnit_det'.ne_zero
  have nd : ∀ᵐ x ∂ρ.map X, (D x).det ≠ 0 := by
    filter_upwards [aS] with x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (charts i x hi).2
  exact ⟨S,D,cS,aS,inj,charts,
    jacobian_countable_chart_density S (fun i ↦ (cS i).measurableSet) aS inj mT ac
      (fun i x hx ↦ (charts i x hx).1) nd⟩

#print axioms chart_transport_density
end
end WassersteinHarmonicMapUniqueness
