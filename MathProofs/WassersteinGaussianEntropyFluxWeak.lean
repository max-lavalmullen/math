import MathProofs.WassersteinGaussianEntropyFluxComplete
import MathProofs.WassersteinGaussianEntropyWeak

/-! The actual weak source entropy derivative is the score paired with
the actual tilted heat flux. No target-integrability assumptions are
inserted into the statement. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianSourceEntropy {d q : ℕ} (τ : Coord d → ℝ) (κ : Kernel (Coord d) (Coord q))
    (x : Coord d) : ℝ :=
  ∫ z, let r := gaussianSourceDensity τ κ x z; r*Real.log r

def gaussianSourceEntropyFlux {d q : ℕ} (τ : Coord d → ℝ) (κ : Kernel (Coord d) (Coord q))
    [IsMarkovKernel κ] (v : Fin d → Phase d q → Coord q) (i : Fin d) (x : Coord d) : ℝ :=
  if hτ : 0 < τ x then
    let s := Real.toNNReal (τ x)
    let hs : s ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'
    let a := fderiv ℝ τ x (Pi.single i 1)
    ∑ j, ∫ z, gaussianObservedScore hs (κ x) j z *
      gaussianEffectiveFlux hs (κ x) (fun y ↦ v i (x,y)) a z j
  else 0

theorem gaussianSourceEntropy_weakFlux {d q : ℕ}
    {Ω U : Set (Coord d)} (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hK : IsCompact (closure U))
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {τ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R)
    (hτa : ∀ x ∈ closure U, a ≤ τ x) (hτb : ∀ x ∈ closure U, τ x ≤ b)
    (hDsq : ∀ y ∈ D, heatNormSq y ≤ R) (i : Fin d) (mv : Measurable (v i)) :
    weakDirectionalDerivative volume U (Pi.single i 1) (gaussianSourceEntropy τ κ)
      (gaussianSourceEntropyFlux τ κ v i) := by
  let e : Coord d := Pi.single i 1
  let L := gaussianSourceEntropy τ κ
  let Q := gaussianSourceEntropyFlux τ κ v i
  let Q' (x : Coord d) := ∫ z, (1+Real.log (gaussianSourceDensity τ κ x z))*
    gaussianSourceDensityDeriv τ κ v i x z
  have W : weakDirectionalDerivative volume U e (U.indicator L) (U.indicator Q') :=
    gaussianSourceEntropy_weakDerivative_admissible hΩ hU hUΩ hK hv hD hκ hτ ha hab hR hτa hτb hDsq i
  have Vi (j : Fin q) : Integrable (fun p ↦ v i p j) (phaseMeasure Ω κ) :=
    (admissible_coordinate_memLp hv i j).integrable (by norm_num)
  have VI : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x) :=
    ae_all_iff.mpr fun j ↦ ((Measure.integrable_compProd_iff (Vi j).aestronglyMeasurable).mp (Vi j)).1
  have ALL : ∀ᵐ x ∂volume, x ∈ Ω → κ x Dᶜ = 0 ∧
      ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x) :=
    (ae_restrict_iff' hΩ).mp (hκ.and VI)
  have E : U.indicator Q' =ᵐ[volume] U.indicator Q := by
    filter_upwards [ALL] with x h
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
      have ht : 0 < τ x := ha.trans_le (hτa x (subset_closure hx))
      have Hy : ∀ᵐ y ∂κ x, heatNormSq y ≤ R :=
        (ae_iff.mpr (h (hUΩ hx)).1).mono hDsq
      have M (j : Fin q) : Measurable (fun y ↦ v i (x,y) j) :=
        (measurable_pi_apply j).comp (mv.comp (measurable_const.prodMk measurable_id))
      have F := gaussianEntropy_source_coefficient_eq_flux_score_compact i x ht M (h (hUΩ hx)).2 hR Hy
      simpa only [Q,Q',gaussianSourceEntropyFlux,dif_pos ht] using F
    · simp [hx]
  intro ψ hs hc hUψ
  have X := W ψ hs hc hUψ
  rw [integral_congr_ae (E.mono fun x hx ↦ congrArg (fun z : ℝ ↦ z*ψ x) hx)] at X
  have A (x : Coord d) : U.indicator L x*fderiv ℝ ψ x e = L x*fderiv ℝ ψ x e := by
    by_cases hx : x ∈ U
    · simp [hx]
    · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hUψ h))]
      simp
  have B (x : Coord d) : U.indicator Q x*ψ x = Q x*ψ x := by
    by_cases hx : x ∈ U
    · simp [hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hUψ h))]
      simp
  simp_rw [A,B] at X
  exact X

#print axioms gaussianSourceEntropy_weakFlux
end
end WassersteinHarmonicMapUniqueness
