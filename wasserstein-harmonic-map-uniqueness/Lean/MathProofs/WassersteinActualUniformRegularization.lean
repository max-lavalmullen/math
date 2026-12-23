import MathProofs.WassersteinActualBalancedLine
import MathProofs.WassersteinPrescribedLineAction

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

theorem actual_line_uniform_regularized_segment {Ω : Set E}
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
      Integrable ((Ioc 0 s).indicator
        (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂l u)) volume ∧
      ∃ (c : Y → ℝ) (L : Set Y), ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
        Integrable c volume ∧ (∫ z, c z ∂volume) = 1 ∧ (∀ z, 0 ≤ c z) ∧
        IsCompact L ∧ K ⊆ L ∧
        ∀ (ε : ℝ) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          (∀ u, 0 ≤ η u) → (∫ u, η u ∂volume) = 1 →
          (∀ u ∉ Icc (-ε) ε, η u = 0) →
          ∀ χ : Y → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
            (∀ z, 0 ≤ χ z) → (∫ z, χ z ∂volume) = 1 →
            tsupport χ ⊆ Metric.closedBall 0 1 →
            ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
            let r := phaseBalancedDensity ρ η χ c δ
            let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
            (∀ u, μ u Lᶜ = 0) ∧
              (∀ t, ε < t → t+ε ≤ s → IsProbabilityMeasure (μ t)) ∧
              ∀ a b : ℝ, a ≤ b → ε < a → b+ε < s →
                wassersteinSquared (μ a) (μ b) ≤ ENNReal.ofReal ((b-a)*
                  ∫ t in Ioc (a-ε) (b+ε), (Ioc 0 s).indicator
                    (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂l u) t) := by
  have good := actual_line_markov_weak_equation oΩ bΩ ch hv mv hK neK sκ hA line hg hB hs inside
  filter_upwards [good] with x hx
  obtain ⟨β,l,il,cβ,ls,mβ,sup,mV,iV,iA,w⟩ := hx
  letI : IsMarkovKernel l := il
  refine ⟨β,l,il,cβ,ls,mβ,?_⟩
  intro ρ V
  letI : IsFiniteMeasure (phaseLineTime s) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have ai : Integrable (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂l u)
      (phaseLineTime s) := by
    have Q := ((Measure.integrable_compProd_iff iA.aestronglyMeasurable).mp iA).2
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using Q
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr ai,?_⟩
  let S : Set Y := (fun p : Y × Y ↦ p.1+p.2) '' (K ×ˢ Metric.closedBall 0 1)
  have cS : IsCompact S := (hK.prod (isCompact_closedBall 0 1)).image
    (continuous_fst.add continuous_snd)
  obtain ⟨c,U,m,cs,cc,ci,cn,cp,_,hSU,mp,hmc⟩ :=
    normalized_bump_positive_near_compact (volume : Measure Y) 0 cS
  have cpos (z : Y) (hz : z ∈ S) : 0 < c z := mp.trans_le (hmc z (hSU hz))
  have ks : K ⊆ S := by
    intro y hy
    exact ⟨(y,0),⟨hy,Metric.mem_closedBall_self (by norm_num)⟩,add_zero y⟩
  refine ⟨c,S ∪ tsupport c,cs,cc,ci,cn,cp,cS.union cc,fun _ hy ↦ Or.inl (ks hy),?_⟩
  intro ε η ηs ηc η0 nη sη χ χs χc χ0 nχ bχ δ δ0 δ1 r μ
  have hS (y : Y) (hy : y ∈ K) (z : Y) (hz : z ∈ tsupport χ) : y+z ∈ S :=
    ⟨(y,z),⟨hy,bχ hz⟩,rfl⟩
  obtain ⟨sL,upper⟩ :=
    balanced_line_prescribed_endpoint_action l mV iV iA hK sup ηs ηc η0 nη sη
      χs χc χ0 nχ cS hS cs cc ci cn cp cpos δ0 δ1 w
  refine ⟨sL,?_ ,upper⟩
  exact fun _ ht0 hts ↦ phase_balanced_law_mass l ηs.continuous ηc η0 nη sη ht0 hts
    χs.continuous χc χ0 nχ ci cp cn δ0.le δ1

#print axioms actual_line_uniform_regularized_segment
end
end WassersteinHarmonicMapUniqueness
