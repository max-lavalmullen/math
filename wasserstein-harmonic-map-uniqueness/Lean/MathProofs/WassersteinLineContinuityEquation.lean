import MathProofs.WassersteinContinuousLawAlongLines
import MathProofs.WassersteinDirectionalObservableFlux

/-! The continuous representative retains the actual Eulerian line
continuity equation, in integrated form for a common countable test family. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

def phaseLineSource (A : Z×ℝ → E) (g : Z → ℝ) (x : Z) (t : ℝ) : X :=
  (T).symm (A (x,t+g x))

theorem phaseLine_ae_pull_of_inside {Ω : Set E} (mΩ : MeasurableSet Ω)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω)
    {Q : X → Prop} (hQ : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), Q x) :
    ∀ᵐ x ∂μ.restrict B, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
      Q (phaseLineSource A g x t) := by
  let U := T ⁻¹' Ω
  have mU : MeasurableSet U := mΩ.preimage (T).continuous.measurable
  let H (z : Z×ℝ) := phaseLineSource A g z.1 z.2
  have mp := (((phase_coordinate_measurePreserving (d:=d+1)).symm
    (T).toHomeomorph.toMeasurableEquiv).comp hA).comp (graphShear_measurePreserving μ hg)
  have L : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 s), Q (H z) := by
    apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
    filter_upwards [mp.quasiMeasurePreserving.ae ((ae_restrict_iff' mU).1 hQ)] with z hz hz'
    apply hz
    change T ((T).symm (A (z.1,z.2+g z.1))) ∈ Ω
    rw [(T).apply_symm_apply]
    exact inside z.1 hz'.1 z.2 hz'.2
  rw [← Measure.prod_restrict] at L
  exact ae_ae_of_ae_prod L

theorem integrated_primitive_eq_of_ae_moment_and_flux
    {s : ℝ} (hs : 0 < s) {M a b : ℝ → ℝ} {N : ℝ}
    (cM : ContinuousOn M (Icc 0 s))
    (cP : ContinuousOn (fun t ↦ N + ∫ u in 0..t, a u) (Icc 0 s))
    (m : M =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] (fun t ↦ N + ∫ u in 0..t, a u))
    (ab : a =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] b) :
    ∀ t ∈ Icc 0 s, M t = M 0 + ∫ u in 0..t, b u := by
  have M_eq := continuousOn_eqOn_of_ae_interval hs cM cP m
  have eq₀ : M 0 = N := by
    have h := M_eq (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs.le⟩)
    simpa only [intervalIntegral.integral_same, add_zero] using h
  intro t ht
  have eqt : (∫ u in 0..t, a u) = ∫ u in 0..t, b u := by
    simp only [intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    have sub : Ioc (0:ℝ) t ⊆ Ioc 0 s := fun _ hu ↦ ⟨hu.1,hu.2.trans ht.2⟩
    exact ae_mono (Measure.restrict_mono_set volume sub) ab
  rw [eq₀,← eqt]
  exact M_eq ht

theorem finite_action_line_projected_primitives {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω)
    {ι : Type*} [Countable ι] (f : ι → Y → ℝ)
    (fs : ∀ i, ContDiff ℝ ∞ (f i)) (fc : ∀ i, HasCompactSupport (f i)) :
    ∀ᵐ x ∂μ.restrict B, ∃ β : ℝ → ProbabilityMeasure K,
      ContinuousOn β (Icc 0 s) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        confinedLaw (β t) = κ (phaseLineSource A g x t)) ∧
      ∀ i t, t ∈ Icc 0 s →
        (∫ y, f i y ∂confinedLaw (β t)) =
          (∫ y, f i y ∂confinedLaw (β 0)) +
          ∫ u in 0..t, ∫ y,
            fderiv ℝ (f i) y (phaseDirectionalVelocity e v (phaseLineSource A g x u,y))
            ∂confinedLaw (β u) := by
  let U := T ⁻¹' Ω
  let G (i : ι) (z : E) := T (fun j ↦ U.indicator
      (fun p ↦ ∫ y, fderiv ℝ (f i) y (v j (p,y)) ∂κ p) ((T).symm z))
  let F (i : ι) (x : Z) (t : ℝ) :=
    directionGrad (G i) e (A (x,t+g x))
  have mU : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  have bU : Bornology.IsBounded U := by
    have eq : U = (T).symm '' Ω := by
      ext x
      constructor
      · intro hx
        exact ⟨T x,hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T ((T).symm y) ∈ Ω
        simpa only [(T).apply_symm_apply] using hy
    rw [eq]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  have Q (i : ι) : ∀ᵐ x ∂μ.restrict B, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
      F i x t = ∫ y, fderiv ℝ (f i) y (phaseDirectionalVelocity e v (phaseLineSource A g x t,y))
        ∂κ (phaseLineSource A g x t) := by
    have h := phase_directional_observable_flux mU bU.measure_lt_top hv e ((fs i).of_le (by simp)) (fc i)
    have R := phaseLine_ae_pull_of_inside oΩ.measurableSet hA hg hB inside h
    filter_upwards [R] with x hx
    filter_upwards [hx] with t ht
    change directionGrad (G i) e (T (phaseLineSource A g x t)) = _ at ht
    simpa only [phaseLineSource, (T).apply_symm_apply, F] using ht
  have M (i : ι) : ∀ᵐ x ∂μ.restrict B, ∃ b : ℝ,
      ContinuousOn (fun t ↦ b + ∫ u in 0..t, F i x u) (Icc 0 s) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        (∫ y,f i y ∂κ (phaseLineSource A g x t)) = b + ∫ u in 0..t, F i x u := by
    obtain ⟨b,hb⟩ := finite_action_smooth_observable_inward_primitive oΩ bΩ ch hv hA line hg hB inside
      (fs i) (fc i)
    filter_upwards [hb] with x hx
    exact ⟨b x,hx.1,hx.2.2⟩
  filter_upwards [finite_action_line_continuous_law oΩ bΩ ch hv hK neK cκ hA line hg hB hs inside,
    ae_all_iff.mpr Q, ae_all_iff.mpr M] with x hβ hQ hM
  obtain ⟨β,cβ,mβ⟩ := hβ
  refine ⟨β,cβ,mβ,?_⟩
  intro i
  obtain ⟨b,cb,mb⟩ := hM i
  let V (t : ℝ) := ∫ y, fderiv ℝ (f i) y
    (phaseDirectionalVelocity e v (phaseLineSource A g x t,y)) ∂confinedLaw (β t)
  let J (t : ℝ) := ∫ y, f i y ∂confinedLaw (β t)
  have cJ : ContinuousOn J (Icc 0 s) :=
    (continuous_compact_law_integral hK (f i) (fs i).continuous).comp_continuousOn cβ
  have jm : J =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] (fun t ↦ b+∫ u in 0..t, F i x u) := by
    filter_upwards [mβ,mb] with t h hh
    change (∫ y, f i y ∂confinedLaw (β t)) = _
    simpa only [h] using hh
  have vq : (F i x) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] V := by
    filter_upwards [hQ i,mβ] with t h hh
    change F i x t = _
    simpa only [V,hh] using h
  exact integrated_primitive_eq_of_ae_moment_and_flux hs cJ cb jm vq

#print axioms phaseLine_ae_pull_of_inside
#print axioms integrated_primitive_eq_of_ae_moment_and_flux
#print axioms finite_action_line_projected_primitives
end
end WassersteinHarmonicMapUniqueness
