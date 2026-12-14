import MathProofs.WassersteinBalancedMomentLimit
import MathProofs.WassersteinCommonCompactActionLimit
import MathProofs.WassersteinShrinkingNormalizedBumps
import MathProofs.WassersteinActualBalancedLine
import MathProofs.WassersteinActualUniformRegularization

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

theorem actual_line_interior_segment_upper {Ω : Set E}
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
      ∀ a b : ℝ, a ≤ b → 0 < a → b < s →
        wassersteinSquared (confinedLaw (β a)) (confinedLaw (β b)) ≤ ENNReal.ofReal ((b-a)*
          ∫ t in Ioc a b, (Ioc 0 s).indicator
            (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂l u) t) := by
  have good := actual_line_uniform_regularized_segment oΩ bΩ ch hv mv hK neK sκ hA line
    hg hB hs inside
  filter_upwards [good] with x hx
  obtain ⟨β,l,il,cβ,ls,mβ,h⟩ := hx
  letI : IsMarkovKernel l := il
  refine ⟨β,l,il,cβ,ls,mβ,?_⟩
  intro V
  let ρ := (phaseLineTime s).compProd l
  obtain ⟨iA,c,L,cs,cc,ci,cn,cp,cL,KL,regular⟩ := h
  refine ⟨iA,?_⟩
  intro a b ab ha hb
  let R : ℝ := min 1 (min a (s-b))/2
  have m0 : 0 < min a (s-b) := lt_min ha (sub_pos.mpr hb)
  have R0 : 0 < R := div_pos (lt_min zero_lt_one m0) (by norm_num)
  have m1 : min (1:ℝ) (min a (s-b)) ≤ 1 := min_le_left _ _
  have m2 : min (1:ℝ) (min a (s-b)) ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min (1:ℝ) (min a (s-b)) ≤ s-b := (min_le_right _ _).trans (min_le_right _ _)
  have R1 : R ≤ 1 := by dsimp [R]; linarith
  have Ra : R < a := by dsimp [R]; linarith
  have Rb : b+R < s := by dsimp [R]; linarith
  let ε := regularizationRadius R
  let δ := regularizationRadius 1
  have e0 (n : ℕ) : 0 < ε n := regularizationRadius_pos R0 n
  have eR (n : ℕ) : ε n ≤ R := regularizationRadius_le R0.le n
  have ea (n : ℕ) : ε n < a := (eR n).trans_lt Ra
  have eb (n : ℕ) : b+ε n < s := (add_le_add_left (eR n) b).trans_lt Rb
  have d0 (n : ℕ) : 0 < δ n := regularizationRadius_pos zero_lt_one n
  have d1 (n : ℕ) : δ n ≤ 1 := regularizationRadius_le zero_le_one n
  obtain ⟨η,ηs,ηc,η0,ηn,ηS⟩ := shrinking_normalized_bumps (volume : Measure ℝ) R0
  obtain ⟨χ,χs,χc,χ0,χn,χS⟩ := shrinking_normalized_bumps (volume : Measure Y) R0
  have ηsupp (n : ℕ) (u : ℝ) (hu : u ∉ Icc (-ε n) (ε n)) : η n u = 0 := by
    by_contra hn
    have hmem : u ∈ Metric.closedBall 0 (ε n) := ηS n ▸ subset_closure hn
    exact hu (abs_le.mp (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hmem))
  have χunit (n : ℕ) : tsupport (χ n) ⊆ Metric.closedBall 0 1 := by
    rw [χS n]
    exact Metric.closedBall_subset_closedBall ((eR n).trans R1)
  let r (n : ℕ) := phaseBalancedDensity ρ (η n) (χ n) c (δ n)
  let M (n : ℕ) (t : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r n (t,z)))
  have B (n : ℕ) := regular (ε n) (η n) (ηs n) (ηc n) (η0 n) (ηn n)
    (ηsupp n) (χ n) (χs n) (χc n) (χ0 n) (χn n) (χunit n) (δ n) (d0 n) (d1 n)
  have hta : a ∈ Icc 0 s := ⟨ha.le,ab.trans hb.le⟩
  have htb : b ∈ Icc 0 s := ⟨ha.le.trans ab,hb.le⟩
  haveI pA (n : ℕ) : IsProbabilityMeasure (M n a) :=
    (B n).2.1 a (ea n) ((add_le_add_right ab _).trans (eb n).le)
  haveI pB (n : ℕ) : IsProbabilityMeasure (M n b) :=
    (B n).2.1 b ((ea n).trans_le ab) (eb n).le
  have old (u : ℝ) : confinedLaw (β u) Lᶜ = 0 := by
    rw [confinedLaw,Measure.map_apply measurable_subtype_coe cL.measurableSet.compl]
    have e : (Subtype.val : K → Y) ⁻¹' Lᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun z hz ↦ hz (KL z.property))
    rw [e,measure_empty]
  have hlim (t : ℝ) (ht : t ∈ Icc a b) (f : Y → ℝ) (fs : ContDiff ℝ ∞ f)
      (fk : HasCompactSupport f) :
      Tendsto (fun n ↦ ∫ z, f z ∂M n t) atTop (𝓝 (∫ z, f z ∂confinedLaw (β t))) := by
    apply phase_balanced_moments_tendsto l hK β cβ
      ⟨hta.1.trans ht.1,ht.2.trans htb.2⟩ mβ
      (regularizationRadius_tendsto R) (regularizationRadius_tendsto R)
      (regularizationRadius_tendsto 1)
      (Eventually.of_forall fun n ↦ ⟨(ea n).trans_le ht.1,
        (add_le_add_right ht.2 _).trans (eb n).le⟩)
      (fun n ↦ (ηs n).continuous) ηc η0 ηn ηsupp (fun n ↦ (χs n).continuous) χc χ0 χn
      (fun n ↦ (χS n).subset) cs.continuous ci cp fs.continuous fk
      (Eventually.of_forall fun n ↦ ⟨(d0 n).le,d1 n⟩)
  exact ambient_endpoint_action_of_smooth_moments cL (neK.mono KL)
    (fun n ↦ (B n).1 a) (fun n ↦ (B n).1 b) (old a) (old b)
    (hlim a ⟨le_rfl,ab⟩) (hlim b ⟨ab,le_rfl⟩) (regularizationRadius_tendsto_pos R0) iA
    (Eventually.of_forall fun n ↦ (B n).2.2 a b ab (ea n) (eb n))

#print axioms actual_line_interior_segment_upper
end
end WassersteinHarmonicMapUniqueness
