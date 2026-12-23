import MathProofs.WassersteinGaussianDefectIntegration
import MathProofs.WassersteinGaussianEntropySourceDissipation
import MathProofs.WassersteinExactHeatedComparison

/-! The logarithmic kinetic defect estimate for a compactly confined
kinetic minimizer, using the exact observed action on the heat
competitor rather than the larger latent action. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianHeatDefect_global_from_cutoff {d q : ℕ} {Ω : Set (Coord d)} (hΩ : IsOpen Ω)
    {D : Set (Coord q)} (hn : D.Nonempty) (hD : IsCompact D) (cD : Convex ℝ D)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    (hκ : ∀ x, κ x Dᶜ = 0) (hMin : InteriorKineticMinimum Ω D κ)
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (hvMin : kineticAction Ω κ v = dirichletEnergy Ω κ) (mv : ∀ i, Measurable (v i))
    {R : ℝ} (hR : 0 ≤ R) (hDS : ∀ y ∈ D, heatNormSq y ≤ R)
    {f : Coord d → ℝ} (hf : ContDiff ℝ ∞ f) (hC : HasCompactSupport f)
    (hFΩ : tsupport f ⊆ Ω) (hF : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let b (x : Coord d) := Real.sqrt ε * f x
      let K (x : Coord d) := ∑ i : Fin d, ∑ j : Fin q, gaussianSourceFiberDefect b κ v i j x
      Integrable K (volume.restrict Ω) ∧ (0 ≤ᵐ[volume.restrict Ω] K) ∧
      (∫ x in Ω, K x) ≤ C*ε*(1+|Real.log ε|) := by
  have supp : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0 := Eventually.of_forall hκ
  choose C hC0 hB using fun i : Fin d ↦ gaussianSourceEntropy_zeroBoundary_and_log_bound
    hΩ hv hD supp hR hDS hf hC hFΩ hF i (mv i)
  let L := ∑ i : Fin d, C i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ hC0 i
  refine ⟨2*L,by positivity,?_⟩
  intro ε hε hε1 b K
  let τ (x : Coord d) := ε*(f x)^2
  let a (i : Fin d) := sourceDirectional (Pi.single i 1) τ
  let Q (i : Fin d) := gaussianSourceEntropyFlux τ κ v i
  let m (i : Fin d) (x : Coord d) := a i x*Q i x
  have B : ContDiff ℝ ∞ b := contDiff_const.mul hf
  have B0 (x : Coord d) : 0 ≤ b x := mul_nonneg (Real.sqrt_nonneg _) (hF x).1
  have BS : tsupport b ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    intro h
    exact hx (by simp [b,show f x = 0 from h])
  have BC : HasCompactSupport b := hC.isCompact.of_isClosed_subset (isClosed_tsupport _) BS
  have heq : (fun y ↦ (b y)^2) = τ := by
    funext y
    dsimp [b,τ]
    rw [mul_pow,Real.sq_sqrt hε.le]
  have comp := interior_minimum_le_exact_heated_action hn hD cD hκ hMin hv hvMin mv B B0 BC (BS.trans hFΩ)
  have Im (i : Fin d) : Integrable (m i) volume :=
    gaussianSourceEntropyFlux_squaredWeight_integrable hΩ hv hD.measurableSet supp hR hDS
      hf hC hFΩ (fun x ↦ (hF x).1) hε i (mv i)
  have mixI (i : Fin d) : Integrable (fun x ↦ (fderiv ℝ (fun y ↦ (b y)^2) x (Pi.single i 1))*
      gaussianSourceEntropyFlux (fun y ↦ (b y)^2) κ v i x) (volume.restrict Ω) := by
    rw [heq]
    exact (Im i).mono_measure Measure.restrict_le_self
  obtain ⟨IK,K0,KK⟩ := gaussianSourceDefect_le_entropy_mixed B B0 BC hv hD supp mv comp mixI
  rw [heq] at KK
  have hm (i : Fin d) : -(∫ x in Ω, m i x) ≤ C i*ε*(1+|Real.log ε|) := by
    have E : (∫ x in Ω, m i x) = ∫ x, m i x := by
      rw [← integral_indicator hΩ.measurableSet]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have fz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun g ↦ hx (hFΩ g))
          have az : a i x = 0 := by
            change sourceDirectional (Pi.single i 1) (fun y ↦ ε*(f y)^2) x = _
            rw [squared_cutoff_directional _ _ hf]
            simp [fz]
          simp [hx,m,az]
    rw [E]
    obtain ⟨A,R⟩ := hB i ε hε hε1
    change -(∫ x, m i x) = _ at A
    rw [A]
    exact (le_abs_self _).trans R
  have hh : -(∑ i : Fin d, ∫ x in Ω, m i x) ≤ L*ε*(1+|Real.log ε|) := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum (fun i _ ↦ hm i)).trans_eq (by dsimp [L]; simp_rw [Finset.sum_mul])
  exact ⟨IK,K0,by
    have T : (1/2:ℝ)*(∫ x in Ω, K x) ≤ L*ε*(1+|Real.log ε|) := KK.trans hh
    linarith⟩

#print axioms gaussianHeatDefect_global_from_cutoff
end
end WassersteinHarmonicMapUniqueness
