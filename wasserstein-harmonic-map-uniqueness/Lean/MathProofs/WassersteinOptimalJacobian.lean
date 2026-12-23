import MathProofs.WassersteinTangentCyclic
import MathProofs.WassersteinOptimalTransportCharts
import MathProofs.WassersteinMixtureChartDensity

/-! Exact Jacobian data for compactly confined quadratic optimal
couplings, including the common-source interpolants of two such maps. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsAddHaarMeasure m]

def StrictSymmetricDifferential (D : E →L[ℝ] E) : Prop :=
  (∀ v w, ⟪D v,w⟫_ℝ = ⟪v,D w⟫_ℝ) ∧ (∀ w ≠ 0, 0 < ⟪w,D w⟫_ℝ)

theorem chart_ae_symm_positive {μ : Measure E} (ac : μ ≪ m)
    {T : E → E} {D : E → E →L[ℝ] E} (S : ℕ → Set E)
    (mS : ∀ i, MeasurableSet (S i)) (aS : ∀ᵐ x ∂μ, x ∈ ⋃ i, S i)
    (cyc : CyclicMonotoneCouplingSet ((fun x ↦ (x,T x)) '' (⋃ i, S i)))
    (der : ∀ i, ∀ x ∈ S i, HasFDerivWithinAt T (D x) (S i) x ∧ (D x).det ≠ 0) :
    (∀ᵐ x ∂μ, StrictSymmetricDifferential (D x)) ∧ AEMeasurable D μ := by
  have R : μ.restrict (⋃ i, S i) = μ := restrict_eq_self_of_ae_mem aS
  refine ⟨?_,?_⟩
  · suffices H : ∀ᵐ x ∂μ.restrict (⋃ i, S i), StrictSymmetricDifferential (D x) by rwa [R] at H
    apply (ae_restrict_iUnion_iff S _).2
    intro i
    suffices H : ∀ᵐ x ∂m.restrict (S i), StrictSymmetricDifferential (D x) by
      exact (ac.restrict _).ae_le H
    have sub : ((fun x ↦ (x,T x)) '' S i) ⊆ ((fun x ↦ (x,T x)) '' (⋃ i, S i)) :=
      image_mono (subset_iUnion S i)
    have cc : CyclicMonotoneCouplingSet ((fun x ↦ (x,T x)) '' S i) :=
      fun p hp L hL ↦ cyc p (sub hp) L (fun q hq ↦ sub (hL q hq))
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div m (S i),ae_restrict_mem (mS i)]
      with x dx hx
    have C := cyclic_graph_tangent dx (der i x hx).1 cc
    exact ⟨linear_cyclic_symmetric (D x) C,linear_cyclic_positive_of_det_ne_zero (D x) C (der i x hx).2⟩
  · suffices H : AEMeasurable D (μ.restrict (⋃ i, S i)) by rwa [R] at H
    exact aemeasurable_iUnion_iff.2 (fun i ↦
      (aemeasurable_fderivWithin m (mS i) (fun x hx ↦ (der i x hx).1)).mono_ac (ac.restrict _))

theorem common_optimal_map_jacobians
    {π σ : Measure (E × E)} [IsProbabilityMeasure π] [IsProbabilityMeasure σ]
    {K : Set E} (hK : IsCompact K) (pK : ∀ᵐ z ∂π, z ∈ K ×ˢ K)
    (sK : ∀ᵐ z ∂σ, z ∈ K ×ˢ K) (popt : AmbientOptimalSquared π)
    (sopt : AmbientOptimalSquared σ) (base : σ.map Prod.fst = π.map Prod.fst)
    (a : π.map Prod.fst ≪ m) (x : π.map Prod.snd ≪ m) (y : σ.map Prod.snd ≪ m) :
    let μ := π.map Prod.fst
    let ν := π.map Prod.snd
    let ξ := σ.map Prod.snd
    ∃ (U V : E → E) (A B : E → E →L[ℝ] E),
      Measurable U ∧ Measurable V ∧ Measurable A ∧ Measurable B ∧
      μ.map U = ν ∧ μ.map V = ξ ∧
      μ.map (fun x ↦ (x,U x)) = π ∧ μ.map (fun x ↦ (x,V x)) = σ ∧
      (∀ᵐ z ∂μ, StrictSymmetricDifferential (A z) ∧ StrictSymmetricDifferential (B z)) ∧
      (∀ᵐ z ∂μ, ν.rnDeriv m (U z) * ENNReal.ofReal |(A z).det| = μ.rnDeriv m z) ∧
      (∀ᵐ z ∂μ, ξ.rnDeriv m (V z) * ENNReal.ofReal |(B z).det| = μ.rnDeriv m z) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        let W := fun z ↦ (1-t) • U z+t • V z
        let μt := μ.map W
        μt ≪ m ∧ (∀ᵐ z ∂μ, μt.rnDeriv m (W z) *
          ENNReal.ofReal |((1-t) • A z+t • B z).det| = μ.rnDeriv m z) := by
  obtain ⟨U,S,Au,mU,mapU,graphU,cS,aS,_,sC,sU,dU,rnU⟩ :=
    ambient_optimal_squared_transport_charts hK pK popt a x
  obtain ⟨V,T,Bv,mV,mapV,graphV,cT,aT,_,tC,sV,dV,rnV⟩ :=
    ambient_optimal_squared_transport_charts hK sK sopt (base.symm ▸ a) y
  rw [base] at mapV graphV aT rnV
  have Sₘ (i) : MeasurableSet (S i) := (cS i).measurableSet
  have Tₘ (i) : MeasurableSet (T i) := (cT i).measurableSet
  have ⟨AP,AM⟩ := chart_ae_symm_positive a S Sₘ aS sC dU
  have ⟨BP,BM⟩ := chart_ae_symm_positive a T Tₘ aT tC dV
  let A := AM.mk Au
  let B := BM.mk Bv
  refine ⟨U,V,A,B,mU,mV,AM.measurable_mk,BM.measurable_mk,mapU,mapV,graphU,graphV,?_,?_,?_,?_⟩
  · filter_upwards [AP,BP,AM.ae_eq_mk,BM.ae_eq_mk] with z ha hb ea eb
    change Au z = A z at ea
    change Bv z = B z at eb
    rw [← ea,← eb]
    exact ⟨ha,hb⟩
  · filter_upwards [rnU,AM.ae_eq_mk] with z hz e
    change Au z = A z at e
    rwa [← e]
  · filter_upwards [rnV,BM.ae_eq_mk] with z hz e
    change Bv z = B z at e
    rwa [← e]
  · intro t ht
    have P : ∀ᵐ z ∂π.map Prod.fst, ∀ w ≠ 0, 0 < ⟪w,Au z w⟫_ℝ ∧ 0 < ⟪w,Bv z w⟫_ℝ := by
      filter_upwards [AP,BP] with z ha hb w h
      exact ⟨ha.2 w h,hb.2 w h⟩
    have h := mix_chart_density a mU mV S T Sₘ Tₘ aS aT
      (fun i z hz ↦ (dU i z hz).1) (fun i z hz ↦ (dV i z hz).1) sU sV P ht
    refine ⟨h.1,?_⟩
    filter_upwards [h.2,AM.ae_eq_mk,BM.ae_eq_mk] with z hz ea eb
    change Au z = A z at ea
    change Bv z = B z at eb
    rwa [← ea,← eb]

#print axioms chart_ae_symm_positive
#print axioms common_optimal_map_jacobians
end
end WassersteinHarmonicMapUniqueness
