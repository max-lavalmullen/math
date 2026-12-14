import MathProofs.WassersteinGaussianSourceLabelIntegral
import MathProofs.WassersteinGaussianLabelTargetRenorm

/-! Actual source renormalization (x-renorm) for the label statistic
of equal mixtures, with all target cutoff terms removed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianSourceLabelStatistic {d q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ ν : Kernel (Coord d) (Coord q)) (x : Coord d) : ℝ :=
  let k := gaussianHeatObservation (q:=q) s hs
  let m := equalMixture (μ x) (ν x)
  ∫ z, (((1/2:ℝ)*observationDensity k (μ x) z)^2)/(observationDensity k m z)

def gaussianSourceLabelFluxPairing {d q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ ν : Kernel (Coord d) (Coord q)) (v : Fin d → Phase d q → Coord q)
    [IsMarkovKernel μ] [IsMarkovKernel ν] (i : Fin d) (x : Coord d) : ℝ :=
  let k := gaussianHeatObservation (q:=q) s hs
  let m := equalMixture (μ x) (ν x)
  let h := observationPredictor k m (mixtureLabel (μ x) (ν x))
  ∑ j : Fin q, ∫ z,
    2*(deriv (fun t ↦ h (Function.update z j t)) (z j)) *
      ((1/2:ℝ)*observationFlux k (μ x) (fun y ↦ v i (x,y) j) z -
        h z*observationFlux k m (fun y ↦ v i (x,y) j) z)

theorem gaussianSourceLabelStatistic_weakRenorm {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hK : IsCompact (closure U))
    {μ ν : Kernel (Coord d) (Coord q)} [IsMarkovKernel μ] [IsMarkovKernel ν]
    [IsFiniteMeasure (phaseMeasure Ω (equalKernel μ ν))] [IsFiniteMeasure (phaseMeasure Ω μ)]
    {v : Fin d → Phase d q → Coord q} (hm : AdmissibleVelocity Ω (equalKernel μ ν) v)
    (hv : AdmissibleVelocity Ω μ v) {D : Set (Coord q)} (hD : IsCompact D)
    (hM : ∀ᵐ x ∂volume.restrict Ω, equalKernel μ ν x Dᶜ = 0)
    (hμ : ∀ᵐ x ∂volume.restrict Ω, μ x Dᶜ = 0)
    {R : ℝ} (hR : 0 ≤ R) (hDsq : ∀ y ∈ D, heatNormSq y ≤ R)
    {s : ℝ≥0} (hs : s ≠ 0) (i : Fin d) (mv : Measurable (v i)) :
    weakDirectionalDerivative volume U (Pi.single i 1)
      (gaussianSourceLabelStatistic hs μ ν) (gaussianSourceLabelFluxPairing hs μ ν v i) := by
  let κ := equalKernel μ ν
  let k := gaussianHeatObservation (q:=q) s hs
  have sp : 0 < (s:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  let T : Coord d → ℝ := fun _ ↦ (s:ℝ)
  let r (x : Coord d) (z : Coord q) := gaussianSourceDensity T κ x z
  let p (x : Coord d) (z : Coord q) := (1/2:ℝ)*gaussianSourceDensity T μ x z
  let rd (x : Coord d) (z : Coord q) := gaussianSourceDensityDeriv T κ v i x z
  let pd (x : Coord d) (z : Coord q) := (1/2:ℝ)*gaussianSourceDensityDeriv T μ v i x z
  let H (x : Coord d) := ∫ z,U.indicator (fun x ↦ (p x z)^2/(r x z)) x
  let L (x : Coord d) := ∫ z,U.indicator (fun x ↦ 2*(p x z/r x z)*pd x z-(p x z/r x z)^2*rd x z) x
  have W : weakDirectionalDerivative volume U (Pi.single i 1) H L :=
    gaussianSourceLabel_integral_weakDerivative hΩ hU hUΩ hK hm hv hD hM hμ hR hDsq sp i mv
  have eqs : Real.toNNReal (s:ℝ) = s := by simp
  have R0 (x : Coord d) (z : Coord q) : r x z = observationDensity k (equalMixture (μ x) (ν x)) z := by
    dsimp only [r]
    rw [gaussianSourceDensity_agrees x z (by exact sp.le),eqs]
    rw [show κ x = equalMixture (μ x) (ν x) from equalKernel_apply μ ν x]
    rfl
  have P0 (x : Coord d) (z : Coord q) : p x z = (1/2:ℝ)*observationDensity k (μ x) z := by
    dsimp only [p]
    rw [gaussianSourceDensity_agrees x z (by exact sp.le),eqs]
    rfl
  have EH (x : Coord d) (hx : x∈U) : H x = gaussianSourceLabelStatistic hs μ ν x := by
    unfold gaussianSourceLabelStatistic
    simp only [H,indicator_of_mem hx,R0,P0,k]
  have FI {η : Kernel (Coord d) (Coord q)} [IsMarkovKernel η] [IsFiniteMeasure (phaseMeasure Ω η)]
      (he : AdmissibleVelocity Ω η v) :
      ∀ᵐ x ∂volume, x∈Ω → ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (η x) := by
    apply (ae_restrict_iff' hΩ).mp
    apply ae_all_iff.mpr
    intro j
    have g := (admissible_coordinate_memLp he i j).integrable (by norm_num)
    exact ((MeasureTheory.Measure.integrable_compProd_iff g.aestronglyMeasurable).mp g).1
  have fM := FI hm
  have fμ := FI hv
  have uM := (ae_restrict_iff' hΩ).mp hM
  have uμ := (ae_restrict_iff' hΩ).mp hμ
  have EL : ∀ᵐ x ∂volume, x∈U → L x = gaussianSourceLabelFluxPairing hs μ ν v i x := by
    filter_upwards [fM,fμ,uM,uμ] with x xM xμ yM yμ hx
    have xy := hUΩ hx
    let vv (y : Coord q) := v i (x,y)
    have vm (j : Fin q) : Measurable (fun y ↦ vv y j) :=
      (measurable_pi_apply j).comp (mv.comp (measurable_const.prodMk measurable_id))
    have mY : ∀ᵐ y ∂equalMixture (μ x) (ν x), heatNormSq y ≤ R := by
      rw [← equalKernel_apply]
      exact (ae_iff.mpr (yM xy)).mono hDsq
    have uY : ∀ᵐ y ∂μ x, heatNormSq y ≤ R := (ae_iff.mpr (yμ xy)).mono hDsq
    have mi (j : Fin q) : Integrable (fun y ↦ vv y j) (equalMixture (μ x) (ν x)) := by
      rw [← equalKernel_apply]
      exact xM xy j
    let m := equalMixture (μ x) (ν x)
    let h := observationPredictor k m (mixtureLabel (μ x) (ν x))
    let A (j : Fin q) (z : Coord q) := (1/2:ℝ)*gaussianEffectiveFlux hs (μ x) vv 0 z j
    let B (j : Fin q) (z : Coord q) := gaussianEffectiveFlux hs m vv 0 z j
    let dA (j : Fin q) (z : Coord q) := deriv (fun t ↦ A j (Function.update z j t)) (z j)
    let dB (j : Fin q) (z : Coord q) := deriv (fun t ↦ B j (Function.update z j t)) (z j)
    have Hq (z : Coord q) : p x z/r x z = h z := by
      rw [P0,R0]
      exact (gaussianActualLabel_posterior hs (μ x) (ν x) z).symm
    have DB (z : Coord q) : rd x z = -(∑ j,dB j z) := by
      have W := gaussianSourceDensityDeriv_eq_neg_div (τ:=T) i x sp z vm (xM xy)
      dsimp only at W
      have H : fderiv ℝ T x (Pi.single i 1) = 0 := by simp [T]
      rw [H] at W
      dsimp only [dB,B,rd]
      simpa only [T,eqs,equalKernel_apply] using W
    have DA (z : Coord q) : pd x z = -(∑ j,dA j z) := by
      have W := gaussianSourceDensityDeriv_eq_neg_div (τ:=T) i x sp z vm (xμ xy)
      dsimp only at W
      have H : fderiv ℝ T x (Pi.single i 1) = 0 := by simp [T]
      rw [H] at W
      let j0 (j : Fin q) (u : Coord q) := gaussianEffectiveFlux hs (μ x) vv 0 u j
      have E (j : Fin q) : dA j z = (1/2:ℝ)*deriv (fun t ↦ j0 j (Function.update z j t)) (z j) := by
        have F := gaussianEffectiveFlux_derivative hs (μ x) j (vm j) (xμ xy j) 0 z
        exact ((F.congr_deriv F.deriv.symm).const_mul (1/2:ℝ)).deriv
      simp only [E,← Finset.mul_sum]
      change (1/2:ℝ)*gaussianSourceDensityDeriv T μ v i x z =
        -((1/2:ℝ)*∑ j,deriv (fun t ↦ j0 j (Function.update z j t)) (z j))
      rw [← mul_neg]
      congr 1
      simpa only [j0,T,eqs] using W
    have ren := gaussianLabel_target_renorm hs (μ x) (ν x) vm (xμ xy) mi hR uY mY
    change (∫ z, 2*h z*(-∑ j,dA j z)-(h z)^2*(-∑ j,dB j z)) = _ at ren
    simp only [L,indicator_of_mem hx,Hq,DA,DB]
    convert ren using 1
    simp only [gaussianSourceLabelFluxPairing,gaussianEffectiveFlux,zero_mul,sub_zero,vv]
  intro ψ hψ hψC hψS
  have Q := W ψ hψ hψC hψS
  rw [← integral_congr_ae (Eventually.of_forall fun x ↦ show
      H x*fderiv ℝ ψ x (Pi.single i 1) =
        gaussianSourceLabelStatistic hs μ ν x*fderiv ℝ ψ x (Pi.single i 1) by
      by_cases hx : x∈U
      · rw [EH x hx]
      · simp only [fderiv_of_notMem_tsupport ℝ (fun hz ↦ hx (hψS hz)),ContinuousLinearMap.zero_apply,mul_zero])]
  rw [← integral_congr_ae (EL.mono fun x xx ↦ show L x*ψ x =
      gaussianSourceLabelFluxPairing hs μ ν v i x*ψ x by
      by_cases hx : x∈U
      · rw [xx hx]
      · rw [image_eq_zero_of_notMem_tsupport (fun hz ↦ hx (hψS hz)),mul_zero,mul_zero])]
  exact Q

#print axioms gaussianSourceLabelStatistic_weakRenorm
end
end WassersteinHarmonicMapUniqueness
