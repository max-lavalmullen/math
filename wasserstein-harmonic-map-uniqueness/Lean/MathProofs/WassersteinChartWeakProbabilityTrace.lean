import MathProofs.WassersteinCompactProbabilityEndpoint
import MathProofs.WassersteinPhaseScalarSlice
import MathProofs.WassersteinCountableSmoothObservables
import MathProofs.WassersteinObservableWeakLimit

/-! On a compact-supported finite-action kernel, the scalar inward
representatives give an actual weak probability-law endpoint on almost
every line. The representative is explicitly replaced on a null set. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1700000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem inward_probability_weakRepresentative_of_dense_tests
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    {s : ℝ} (hs : 0 < s) (m : ℝ → Measure Y) [pm : ∀ t, IsProbabilityMeasure (m t)]
    (sm : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), m t Kᶜ = 0)
    {D : Set C(K,ℝ)} (dc : D.Countable) (dd : Dense D)
    (f : D → Y → ℝ) (fe : ∀ (r : D) (y : K), r.val y = f r y)
    (test : ∀ r : D, ∃ (L : ℝ) (u : ℝ → ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), (∫ y,f r y ∂m t) = u t) ∧
      Tendsto u (𝓝[Ioc 0 s] 0) (𝓝 L)) :
    ∃ (a : ProbabilityMeasure K) (β : ℝ → ProbabilityMeasure K),
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        (β t : Measure K).map Subtype.val = m t) ∧
      Tendsto β (𝓝[Ioc 0 s] 0) (𝓝 a) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Countable D := dc.to_subtype
  choose L u eqh limh using test
  let S := {t : ℝ | m t Kᶜ = 0 ∧ ∀ r : D, (∫ y, f r y ∂m t) = u r t}
  have aeS : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), t ∈ S := by
    filter_upwards [sm,ae_all_iff.mpr eqh] with t st ht
    exact ⟨st,ht⟩
  let F := 𝓝[Ioc 0 s] (0:ℝ) ⊓ 𝓟 S
  letI : NeBot F := Filter.inf_principal_neBot_iff.mpr
    (fun W w ↦ inward_interval_filter_ae_intersects hs w aeS)
  let z : K := ⟨neK.choose,neK.choose_spec⟩
  let δ : ProbabilityMeasure K := ⟨Measure.dirac z,Measure.dirac.isProbabilityMeasure⟩
  let em := MeasurableEmbedding.subtype_coe hK.measurableSet
  have holds (t : ℝ) (ht : t ∈ S) : ((m t).comap (Subtype.val : K → Y)).map Subtype.val = m t := by
    rw [map_comap_subtype_coe hK.measurableSet,
      restrict_eq_self_of_ae_mem (ae_iff.mpr ht.1)]
  let α (t : ℝ) : ProbabilityMeasure K :=
    if ht : t ∈ S then
      ⟨(m t).comap Subtype.val,⟨by
        have e := congrArg (fun l : Measure Y ↦ l univ) (holds t ht)
        change (((m t).comap (Subtype.val : K → Y)).map Subtype.val) univ = m t univ at e
        rwa [Measure.map_apply em.measurable MeasurableSet.univ,preimage_univ,measure_univ (μ:=m t)] at e⟩⟩ else δ
  have αm (t : ℝ) (ht : t ∈ S) : (α t : Measure K).map Subtype.val = m t := by
    rw [show α t = _ from dif_pos ht]
    exact holds t ht
  have S_F : S ∈ F := mem_inf_of_right (mem_principal_self S)
  have ml (r : D) : Tendsto (fun t ↦ ∫ y : K, r.val y ∂(α t : Measure K)) F (𝓝 (L r)) := by
    apply ((limh r).mono_left inf_le_left).congr'
    filter_upwards [S_F] with t ht
    simp_rw [fe r]
    rw [← em.integral_map (μ:=(α t : Measure K)) (f r), αm t ht]
    exact (ht.2 r).symm
  obtain ⟨a,ha⟩ := compact_probability_weak_endpoint_of_dense_moments α dd
    (fun r hr ↦ ⟨L ⟨r,hr⟩,ml ⟨r,hr⟩⟩)
  let β := S.piecewise α (fun _ ↦ a)
  refine ⟨a,β,aeS.mono (fun t ht ↦ by rw [show β t = α t from piecewise_eq_of_mem _ _ _ ht]; exact αm t ht),?_⟩
  intro W hw
  obtain ⟨A,hA,B,hB,sub⟩ := mem_inf_iff_superset.mp (ha hw)
  have haW : a ∈ W := mem_of_mem_nhds hw
  change β ⁻¹' W ∈ 𝓝[Ioc 0 s] (0:ℝ)
  refine mem_of_superset hA (fun t ht ↦ ?_)
  change β t ∈ W
  by_cases htS : t ∈ S
  · rw [show β t = α t from piecewise_eq_of_mem _ _ _ htS]
    exact sub ⟨ht, (mem_principal.mp hB) htS⟩
  · rw [show β t = a from piecewise_eq_of_notMem _ _ _ htS]
    exact haW

theorem finite_action_chart_weak_probability_trace {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω) :
    ∀ᵐ x ∂μ.restrict B, ∃ (a : ProbabilityMeasure K) (β : ℝ → ProbabilityMeasure K),
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        (β t : Measure K).map Subtype.val = κ ((T).symm (A (x,t+g x)))) ∧
      Tendsto β (𝓝[Ioc 0 s] 0) (𝓝 a) := by
  classical
  let U := T ⁻¹' Ω
  have mu : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  let H := fun z : Z × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  have mC := ((phase_coordinate_measurePreserving (d:=d+1)).symm (T).toHomeomorph.toMeasurableEquiv).comp hH
  have suppF : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 s), κ ((T).symm (H z)) Kᶜ = 0 := by
    apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
    filter_upwards [mC.quasiMeasurePreserving.ae ((ae_restrict_iff' mu).1 cκ)] with z hz hz'
    apply hz
    change T ((T).symm (H z)) ∈ Ω
    rw [(T).apply_symm_apply]
    exact inside z.1 hz'.1 z.2 hz'.2
  rw [← Measure.prod_restrict] at suppF
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨D,ds,dc,dd⟩ := (target_smooth_algebra_dense hK).exists_countable_dense_subset
  letI : Countable D := dc.to_subtype
  have has (r : D) : ∃ f : Y → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x : K, r.val x = f x := ds r.property
  choose f fs fc fe using has
  have tests (r : D) : ∀ᵐ x ∂μ.restrict B, ∃ (L : ℝ) (u : ℝ → ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        (∫ y,f r y ∂κ ((T).symm (H (x,t)))) = u t) ∧
      Tendsto u (𝓝[Ioc 0 s] 0) (𝓝 L) := by
    obtain ⟨b,hb⟩ := finite_action_smooth_observable_inward_primitive oΩ bΩ ch hv hA line hg hB inside
      (fs r) (fc r)
    filter_upwards [hb] with x h
    dsimp only at h
    refine ⟨b x,_,h.2.2,?_⟩
    have l := (h.1 0 ⟨le_rfl,hs.le⟩).tendsto
    rw [h.2.1] at l
    exact l.mono_left (nhdsWithin_mono _ (fun _ ht ↦ ⟨ht.1.le,ht.2⟩))
  filter_upwards [ae_ae_of_ae_prod suppF,ae_all_iff.mpr tests] with x sx tx
  let m (t : ℝ) := κ ((T).symm (H (x,t)))
  letI : ∀ t, IsProbabilityMeasure (m t) := fun t ↦ inferInstanceAs
    (IsProbabilityMeasure (κ ((T).symm (H (x,t)))))
  exact inward_probability_weakRepresentative_of_dense_tests hK neK hs m sx dc dd f fe tx

#print axioms inward_probability_weakRepresentative_of_dense_tests
#print axioms finite_action_chart_weak_probability_trace
end
end WassersteinHarmonicMapUniqueness
