import MathProofs.WassersteinConfinedNoiseGeometry
import MathProofs.WassersteinConfinedBaseRecovery

/-! Regular-law recovery in the actual compact metric and power energy.
Inward randomized convex blending handles singular source laws and gives
the precise energy bound required for common-base compactness. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "ℒ" => (volume : Measure Y)

theorem confined_affinityMass_entropy {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hK : IsCompact K) (a : ProbabilityMeasure K) :
    (cellAffinityMass β (confinedLaw a) ℒ univ).toReal = -confinedPowerEnergy β a ∧
    cellAffinityMass β (confinedLaw a) ℒ univ ≠ ⊤ := by
  let μ := confinedLaw a
  have em : MeasurableEmbedding (Subtype.val : K → Y) := .subtype_coe hK.measurableSet
  have h0 : μ Kᶜ = 0 := by
    change (a : Measure K).map Subtype.val Kᶜ = 0
    rw [em.map_apply,show Subtype.val ⁻¹' Kᶜ = (∅ : Set K) by ext x; simp,measure_empty]
  haveI : IsFiniteMeasure ((ℒ).restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hK.measure_lt_top⟩
  have hzero : μ.rnDeriv ℒ =ᵐ[(ℒ).restrict Kᶜ] 0 := by
    apply (lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ ℒ)).mp
    exact le_antisymm ((Measure.setLIntegral_rnDeriv_le Kᶜ).trans_eq h0) bot_le
  let g (y : Y) := (μ.rnDeriv ℒ y)^β
  have cut : g =ᵐ[ℒ] K.indicator g := by
    apply ae_of_ae_restrict_of_ae_restrict_compl K
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact (indicator_of_mem hx _).symm
    · filter_upwards [ae_restrict_mem hK.measurableSet.compl,hzero] with x hx hz
      change μ.rnDeriv ℒ x = 0 at hz
      have hx' : x ∉ K := hx
      simp [g,hz,indicator_of_notMem hx',ENNReal.zero_rpow_of_pos b0]
  have eq : cellAffinityMass β μ ℒ univ = cellAffinityMass β μ ((ℒ).restrict K) univ := by
    simp only [cellAffinityMass,setLIntegral_univ]
    change (∫⁻ x,g x ∂ℒ) = _
    rw [lintegral_congr_ae cut,lintegral_indicator hK.measurableSet]
    exact lintegral_congr_ae ((rnDeriv_reference_restrict μ ℒ hK.measurableSet).mono
      fun x h ↦ by simp only [g,h])
  rw [show confinedLaw a = μ from rfl,eq]
  exact ⟨(negative_powerEntropy_on_compact_reference b0 b1 μ hK h0).symm,
    cellAffinityMass_finite b0 b1 μ ((ℒ).restrict K) univ⟩

theorem noisyBlendLaw_entropy_bound {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hK : IsCompact K) (a b : ProbabilityMeasure K) (cK : Convex ℝ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (tl : t < 1) :
    confinedPowerEnergy β (noisyBlendLaw a b cK ht) ≤
      ((1-t)^q)^(1-β)*confinedPowerEnergy β a := by
  let μ := dilatedLaw (1-t) (confinedLaw a)
  let ρ := dilatedLaw t (confinedLaw b)
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((confinedLaw a).map _))
  haveI : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_map (measurable_const_smul _).aemeasurable
  have H := lawPlusNoise_affinityMass_gain b0 b1 μ ρ
  change cellAffinityMass β (dilatedLaw (1-t) (confinedLaw a)) ℒ univ ≤
    cellAffinityMass β (lawPlusNoise (dilatedLaw (1-t) (confinedLaw a))
      (dilatedLaw t (confinedLaw b))) ℒ univ at H
  rw [← confinedLaw_noisyBlend a b cK ht,dilatedLaw_affinityMass β b0.le b1.le (sub_pos.mpr tl)] at H
  have F := confined_affinityMass_entropy b0 b1 hK (noisyBlendLaw a b cK ht)
  have E := confined_affinityMass_entropy b0 b1 hK a
  have L := ENNReal.toReal_mono F.2 H
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr tl.le) q),
    E.1,F.1] at L
  linarith only [L]

theorem confined_power_has_regular_recovery {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hK : IsCompact K) (cK : Convex ℝ K) (v0 : ℒ K ≠ 0) (a : ProbabilityMeasure K) :
    ∃ a' : ℕ → ProbabilityMeasure K,
      (∀ n, confinedLaw (a' n) ≪ ℒ) ∧ Tendsto a' atTop (𝓝 a) ∧
        Tendsto (confinedPowerEnergy β ∘ a') atTop (𝓝 (confinedPowerEnergy β a)) := by
  obtain ⟨b,ab⟩ := exists_confined_ac_law hK v0
  have k0 : K.Nonempty := nonempty_iff_ne_empty.mpr (by intro e; exact v0 (by simp [e]))
  let t (n : ℕ) := (1:ℝ)/((n:ℝ)+2)
  have t0 (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have t1 (n : ℕ) : t n < 1 := (div_lt_one (by positivity : 0 < (n:ℝ)+2 )).mpr (by linarith [show 0 ≤ (n:ℝ) by positivity])
  have ht (n : ℕ) : t n ∈ Icc (0:ℝ) 1 := ⟨(t0 n).le,(t1 n).le⟩
  let A (n : ℕ) := noisyBlendLaw a b cK (ht n)
  have ac (n : ℕ) := noisyBlendLaw_ac a b cK (ht n) (t0 n) ab
  have tl : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add
      (tendsto_const_nhds (x:=(2:ℝ))))
  obtain ⟨R,sub⟩ := (Metric.isBounded_iff_subset_ball (0:Y)).mp hK.isBounded
  let C := max R 0
  have C0 : 0 ≤ C := le_max_right _ _
  have bound (z : Y) (hz : z ∈ K) : dist z (0:Y) ≤ C :=
    (show dist z (0:Y) < R from sub hz).le.trans (le_max_left _ _)
  have e (n : ℕ) : confinedProbabilityDist (A n) a ^ 2 ≤ (q:ℝ)*(2*C)^2*t n^2 := by
    rw [confinedProbabilityDist_comm hK k0 (A n) a]
    exact noisyBlendLaw_transport_bound hK C C0 bound a b cK (ht n)
  have U : Tendsto (fun n ↦ (q:ℝ)*(2*C)^2*t n^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (tl.pow 2).const_mul ((q:ℝ)*(2*C)^2)
  have Z : Tendsto (fun n ↦ confinedProbabilityDist (A n) a ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds U (fun _ ↦ sq_nonneg _) e
  have Z' : Tendsto (fun n ↦ confinedProbabilityDist (A n) a) atTop (𝓝 0) := by
    have L := Real.continuous_sqrt.continuousAt.tendsto.comp Z
    change Tendsto (fun n : ℕ ↦ √(confinedProbabilityDist (A n) a ^ 2)) atTop (𝓝 (√(0:ℝ))) at L
    have eq (n : ℕ) : √(confinedProbabilityDist (A n) a ^ 2) = confinedProbabilityDist (A n) a :=
      Real.sqrt_sq (show 0 ≤ confinedProbabilityDist (A n) a from ENNReal.toReal_nonneg)
    simpa only [Real.sqrt_zero,eq] using L
  have hA := (confined_weak_iff_dist_tendsto_zero hK k0 A a).mpr Z'
  refine ⟨A,ac,hA,?_⟩
  have lsc : LowerSemicontinuous (confinedPowerEnergy (K:=K) β) :=
    confined_powerEntropy_lowerSemicontinuous b0 b1 hK
  have top (n : ℕ) : confinedPowerEnergy β (A n) ≤ ((1-t n)^q)^(1-β)*confinedPowerEnergy β a :=
    noisyBlendLaw_entropy_bound b0 b1 hK a b cK (ht n) (t1 n)
  have TF : Tendsto (fun n ↦ ((1-t n)^q)^(1-β)*confinedPowerEnergy β a)
      atTop (𝓝 (confinedPowerEnergy β a)) := by
    have S := ((tendsto_const_nhds (x:=(1:ℝ))).sub tl).pow q
    have w := (Real.continuous_rpow_const (sub_nonneg.mpr b1.le)).continuousAt.tendsto.comp S
    change Tendsto (fun n : ℕ ↦ ((1-t n)^q)^(1-β)) atTop (𝓝 ((((1:ℝ)-0)^q)^(1-β))) at w
    simpa only [sub_zero,one_pow,Real.one_rpow,one_mul] using w.mul_const (confinedPowerEnergy β a)
  rw [tendsto_order]
  refine ⟨fun r hr ↦ hA.eventually (lsc a r hr),fun r hr ↦ ?_⟩
  filter_upwards [TF.eventually_lt_const hr] with n hn
  exact (top n).trans_lt hn

theorem confined_power_common_base_of_ac_triples {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hK : IsCompact K) (k0 : K.Nonempty) (cK : Convex ℝ K) (v0 : ℒ K ≠ 0)
    (reg_conv : ∀ a x y : ProbabilityMeasure K,
      confinedLaw a ≪ ℒ → confinedLaw x ≪ ℒ → confinedLaw y ≪ ℒ →
      ∃ p, OptimalCommonBaseTriple p a x y ∧ TripleEntropyBound cK (confinedPowerEnergy β) p x y) :
    @HasCommonBaseSquaredConvexity (ProbabilityMeasure K) (confinedWassersteinMetric hK k0)
      (confinedPowerEnergy β) :=
  confined_power_common_base_of_regular_recovery b0 b1 hK k0 cK reg_conv
    (confined_power_has_regular_recovery b0 b1 hK cK v0)

#print axioms confined_affinityMass_entropy
#print axioms noisyBlendLaw_entropy_bound
#print axioms confined_power_has_regular_recovery
#print axioms confined_power_common_base_of_ac_triples
end
end WassersteinHarmonicMapUniqueness
