import MathProofs.WassersteinQuadraticCyclic
import MathProofs.WassersteinCyclicTransportCharts

/-! For the true quadratic cost, compactly confined optimal couplings
with AC marginals have nonsmooth chart Jacobians and exact RN identities. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsAddHaarMeasure m]

def AmbientOptimalSquared (π : Measure (E × E)) : Prop :=
  ∀ τ : Measure (E × E), τ.map Prod.fst = π.map Prod.fst → τ.map Prod.snd = π.map Prod.snd →
    (∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖^2) ∂π) ≤ ∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖^2) ∂τ

theorem ambient_optimal_squared_cyclic {π : Measure (E × E)} [IsProbabilityMeasure π]
    {K : Set E} (hK : IsCompact K) (aK : ∀ᵐ z ∂π, z ∈ K ×ˢ K)
    (opt : AmbientOptimalSquared π) : CyclicMonotoneCouplingSet π.support := by
  obtain ⟨M,hM⟩ := hK.isBounded.exists_norm_le
  let A : ℝ := (2 * max 0 M)^2
  let f (z : E × E) := min A (‖z.1-z.2‖^2)
  have fc : Continuous f := continuous_const.min ((continuous_fst.sub continuous_snd).norm.pow 2)
  have nn (z : E × E) : 0 ≤ f z := le_min (sq_nonneg _) (sq_nonneg _)
  have ub (z : E × E) : f z ≤ A := min_le_left _ _
  let c : BoundedContinuousFunction (E × E) ℝ := .mkOfBound ⟨f,fc⟩ A (fun x y ↦ by
    change dist (f x) (f y) ≤ A
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [nn x,nn y,ub x,ub y])
  have eq (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) : c (x,y) = ‖x-y‖^2 := by
    change min A (‖x-y‖^2) = ‖x-y‖^2
    apply min_eq_right
    have N := (norm_sub_le x y).trans (add_le_add (hM x hx) (hM y hy))
    have G : ‖x-y‖ ≤ 2*max 0 M := N.trans (by linarith [le_max_right (0:ℝ) M])
    exact pow_le_pow_left₀ (norm_nonneg _) G _
  have mK := hK.measurableSet
  have supp : π.support ⊆ K ×ˢ K := support_subset_of_isClosed (hK.isClosed.prod hK.isClosed) aK
  apply integral_optimal_quadratic_cyclic_support (c:=c) ?_ supp eq
  intro τ h₁ h₂
  haveI : IsProbabilityMeasure τ := ⟨by
    have H := Measure.map_apply (μ:=τ) measurable_fst MeasurableSet.univ
    simpa only [h₁,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ] using H.symm⟩
  have pa : ∀ᵐ z ∂π.map Prod.fst, z ∈ K :=
    (ae_map_iff (μ:=π) (p:=fun x ↦ x ∈ K) measurable_fst.aemeasurable mK).2
      (aK.mono (fun _ hz ↦ hz.1))
  have pb : ∀ᵐ z ∂π.map Prod.snd, z ∈ K :=
    (ae_map_iff (μ:=π) (p:=fun x ↦ x ∈ K) measurable_snd.aemeasurable mK).2
      (aK.mono (fun _ hz ↦ hz.2))
  have ta : ∀ᵐ z ∂τ, z.1 ∈ K :=
    ae_of_ae_map (p:=fun x ↦ x ∈ K) measurable_fst.aemeasurable (h₁.symm ▸ pa)
  have tb : ∀ᵐ z ∂τ, z.2 ∈ K :=
    ae_of_ae_map (p:=fun x ↦ x ∈ K) measurable_snd.aemeasurable (h₂.symm ▸ pb)
  have int_eq (σ : Measure (E × E)) [IsFiniteMeasure σ] (hs : ∀ᵐ z ∂σ, z ∈ K ×ˢ K) :
      ENNReal.ofReal (∫ z, c z ∂σ) = ∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖^2) ∂σ := by
    rw [ofReal_integral_eq_lintegral_ofReal (c.integrable σ) (ae_of_all _ nn)]
    apply lintegral_congr_ae
    filter_upwards [hs] with z hz
    simpa only [Prod.mk.eta] using congrArg ENNReal.ofReal (eq z.1 hz.1 z.2 hz.2)
  have L := opt τ h₁ h₂
  rw [← int_eq π aK,← int_eq τ (ta.and tb)] at L
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg nn)).mp L

theorem ambient_optimal_squared_transport_charts
    {π : Measure (E × E)} [IsProbabilityMeasure π] {K : Set E}
    (hK : IsCompact K) (aK : ∀ᵐ z ∂π, z ∈ K ×ˢ K) (opt : AmbientOptimalSquared π)
    (ac₁ : π.map Prod.fst ≪ m) (ac₂ : π.map Prod.snd ≪ m) :
    ∃ (T : E → E) (S : ℕ → Set E) (D : E → E →L[ℝ] E),
      Measurable T ∧ (π.map Prod.fst).map T = π.map Prod.snd ∧
      (π.map Prod.fst).map (fun x ↦ (x,T x)) = π ∧
      (∀ i, IsCompact (S i)) ∧ (∀ᵐ x ∂π.map Prod.fst, x ∈ ⋃ i, S i) ∧
      InjOn T (⋃ i, S i) ∧
      CyclicMonotoneCouplingSet ((fun x ↦ (x,T x)) '' (⋃ i, S i)) ∧
      (∀ x ∈ ⋃ i, S i, ∀ y ∈ ⋃ i, S i, x ≠ y → 0 < ⟪x-y,T x-T y⟫_ℝ) ∧
      (∀ i, ∀ x ∈ S i, HasFDerivWithinAt T (D x) (S i) x ∧ (D x).det ≠ 0) ∧
      (∀ᵐ x ∂π.map Prod.fst, (π.map Prod.snd).rnDeriv m (T x) *
        ENNReal.ofReal |(D x).det| = (π.map Prod.fst).rnDeriv m x) := by
  have inc : π.support ⊆ K ×ˢ K := support_subset_of_isClosed (hK.isClosed.prod hK.isClosed) aK
  have hS : IsCompact π.support := (hK.prod hK).of_isClosed_subset isClosed_support inc
  exact cyclic_transport_charts hS support_mem_ae (ambient_optimal_squared_cyclic hK aK opt) ac₁ ac₂

#print axioms ambient_optimal_squared_cyclic
#print axioms ambient_optimal_squared_transport_charts
end
end WassersteinHarmonicMapUniqueness
