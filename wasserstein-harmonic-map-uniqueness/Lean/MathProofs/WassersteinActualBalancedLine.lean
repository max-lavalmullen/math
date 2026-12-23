import MathProofs.WassersteinBalancedLineLaws
import MathProofs.WassersteinBalancedLineAction
import MathProofs.WassersteinLineWeakContinuity

/-! Preserve the original chart law, original projected velocity, and
continuous endpoint representative in the regularized line construction. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2600000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem actual_line_markov_weak_equation {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (sκ : ∀ᵐ x ∂(volume.restrict ((T) ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω) :
    ∀ᵐ x ∂μ.restrict B, ∃ β : ℝ → ProbabilityMeasure K, ∃ l : Kernel ℝ Y,
      IsMarkovKernel l ∧ ContinuousOn β (Icc 0 s) ∧
      (∀ u, l u = κ (phaseLineSource A g x u)) ∧
      (∀ᵐ u ∂phaseLineTime s, confinedLaw (β u) = l u) ∧
      let ρ := (phaseLineTime s).compProd l
      let V (p : ℝ×Y) := phaseDirectionalVelocity e v (phaseLineSource A g x p.1,p.2)
      (∀ᵐ p ∂ρ, p.2 ∈ K) ∧ Measurable V ∧ Integrable V ρ ∧
      Integrable (fun p ↦ ‖dualEuclidean q (V p)‖^2) ρ ∧
      ∀ f : Y → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ 0 = 0 → ψ s = 0 →
        (∫ t in Ioc 0 s, (∫ y, f y ∂l t)*deriv ψ t) =
          -(∫ t in Ioc 0 s, (∫ y, fderiv ℝ f y (V (t,y)) ∂l t)*ψ t) := by
  have hsupp := phaseLine_ae_pull_of_inside oΩ.measurableSet hA hg hB inside sκ
  have hact := phaseLine_projected_action_finite oΩ.measurableSet hA hg hB inside hv e
  have hweak := finite_action_line_weak_tensor_tests oΩ bΩ ch hv mv hK neK sκ hA line hg hB hs inside
  filter_upwards [hsupp,hact,hweak] with x sx ax wx
  obtain ⟨β,cβ,mβ,wβ⟩ := wx
  let H (u : ℝ) := phaseLineSource A g x u
  have mH : Measurable H := (T).symm.continuous.measurable.comp
    (hA.measurable.comp (measurable_const.prodMk (measurable_id.add_const (g x))))
  let J := phaseLineTime s
  letI : IsFiniteMeasure J := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let l := κ.comap H mH
  letI : IsMarkovKernel l := inferInstanceAs (IsMarkovKernel (κ.comap H mH))
  let ρ := J.compProd l
  let V (p : ℝ×Y) := phaseDirectionalVelocity e v (H p.1,p.2)
  have mV : Measurable V := by
    unfold V phaseDirectionalVelocity
    exact Finset.measurable_fun_sum _ (fun i _ ↦
      measurable_const.smul ((mv i).comp ((mH.comp measurable_fst).prodMk measurable_snd)))
  have atime : Integrable (fun t ↦ ∫ y, ‖dualEuclidean q (V (t,y))‖^2 ∂l t) J := ax.1
  have astate : ∀ᵐ t ∂J, Integrable (fun y ↦ ‖dualEuclidean q (V (t,y))‖^2) (l t) := ax.2
  have iV : Integrable V ρ := line_velocity_integrable_of_fiber_square l V mV astate atime
  have mQ : Measurable (fun p ↦ ‖dualEuclidean q (V p)‖^2) :=
    ((dualEuclidean q).measurable.comp mV).norm.pow_const _
  have iQ : Integrable (fun p ↦ ‖dualEuclidean q (V p)‖^2) ρ := by
    apply (Measure.integrable_compProd_iff mQ.aestronglyMeasurable).mpr
    refine ⟨astate,?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using atime
  have L : ∀ᵐ u ∂J, confinedLaw (β u) = l u := mβ
  have S : ∀ᵐ p ∂ρ, p.2 ∈ K := by
    apply Measure.ae_compProd_of_ae_ae (hK.measurableSet.preimage measurable_snd)
    filter_upwards [sx] with u hu
    exact ae_iff.mpr hu
  refine ⟨β,l,inferInstance,cβ,fun _ ↦ rfl,L,S,mV,iV,iQ,?_⟩
  intro f fs fc ψ ψs ψ0 ψs'
  have W := wβ f fs fc ψ ψs ψ0 ψs'
  have e0 : (∫ u, (∫ y, f y ∂confinedLaw (β u))*deriv ψ u ∂J) =
      ∫ u, (∫ y, f y ∂l u)*deriv ψ u ∂J := by
    apply integral_congr_ae
    filter_upwards [L] with u hu
    rw [hu]
  have e1 : (∫ u, (∫ y, fderiv ℝ f y (V (u,y)) ∂confinedLaw (β u))*ψ u ∂J) =
      ∫ u, (∫ y, fderiv ℝ f y (V (u,y)) ∂l u)*ψ u ∂J := by
    apply integral_congr_ae
    filter_upwards [L] with u hu
    rw [hu]
  change (∫ u, (∫ y, f y ∂confinedLaw (β u))*deriv ψ u ∂J) =
    -(∫ u, (∫ y, fderiv ℝ f y (V (u,y)) ∂confinedLaw (β u))*ψ u ∂J) at W
  rwa [e0,e1] at W

theorem actual_line_balanced_laws_ready_for_transport {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (sκ : ∀ᵐ x ∂(volume.restrict ((T) ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω) :
    ∀ᵐ x ∂μ.restrict B, ∃ β : ℝ → ProbabilityMeasure K, ∃ l : Kernel ℝ Y,
      IsMarkovKernel l ∧ ContinuousOn β (Icc 0 s) ∧
      (∀ u, l u = κ (phaseLineSource A g x u)) ∧
      (∀ᵐ u ∂phaseLineTime s, confinedLaw (β u) = l u) ∧
      let ρ := (phaseLineTime s).compProd l
      let V (p : ℝ×Y) := phaseDirectionalVelocity e v (phaseLineSource A g x p.1,p.2)
      ∀ (ε : ℝ) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        (∀ u, 0 ≤ η u) → (∫ u, η u ∂volume) = 1 →
        (∀ u ∉ Icc (-ε) ε, η u = 0) →
        ∀ χ : Y → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
          (∀ z, 0 ≤ χ z) → (∫ z, χ z ∂volume) = 1 →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∃ (c : Y → ℝ) (S : Set Y), ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
            Integrable c volume ∧ (∫ z, c z ∂volume) = 1 ∧ (∀ z, 0 ≤ c z) ∧ IsCompact S ∧
            let r := phaseBalancedDensity ρ η χ c δ
            let U := phaseBalancedVelocity ρ V η χ c δ
            ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ U ∧ tsupport U ⊆ univ ×ˢ S ∧
            (∀ t, ε < t → t+ε < s →
              IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (r (t,z)))) ∧
              ∀ f : Y → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
                HasDerivAt (fun u ↦ ∫ z, f z*r (u,z) ∂volume)
                  (∫ z, r (t,z)*fderiv ℝ f z (U (t,z)) ∂volume) t) ∧
            ∀ a b : ℝ, a ≤ b →
              (∫ t in Ioc a b, ∫ z, r (t,z)*‖dualEuclidean q (U (t,z))‖^2 ∂volume) ≤
                ∫ t in Ioc (a-ε) (b+ε), (Ioc 0 s).indicator
                  (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂l u) t := by
  have good := actual_line_markov_weak_equation oΩ bΩ ch hv mv hK neK sκ hA line hg hB hs inside
  filter_upwards [good] with x hx
  obtain ⟨β,l,il,cβ,ls,mβ,sup,mV,iV,iA,w⟩ := hx
  letI : IsMarkovKernel l := il
  refine ⟨β,l,il,cβ,ls,mβ,?_⟩
  intro ρ V ε η ηs ηc η0 nη sη χ χs χc χ0 nχ δ δ0 δ1
  have help := balanced_line_satisfies_weak_equation l V iV hK sup ηs ηc η0 nη sη
    χs χc χ0 nχ δ0 δ1 w
  obtain ⟨c,S,cs,cc,ci,cn,cp,cS,rs,Us,Uc,hweak⟩ := help
  refine ⟨c,S,cs,cc,ci,cn,cp,cS,rs,Us,Uc,hweak,?_⟩
  intro a b hab
  exact phase_balanced_action_euclidean hab l mV iV iA ηs.continuous ηc η0 nη sη
    χs.continuous χc χ0 nχ δ0.le δ1 cs.continuous.measurable cp

#print axioms actual_line_balanced_laws_ready_for_transport
#print axioms actual_line_markov_weak_equation
end
end WassersteinHarmonicMapUniqueness
