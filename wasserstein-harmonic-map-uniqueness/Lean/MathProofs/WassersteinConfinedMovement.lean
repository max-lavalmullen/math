import MathProofs.WassersteinConfinedEntropyLSC
import MathProofs.WassersteinConfinedMetric
import MathProofs.WassersteinCompactLawSpace
import MathProofs.WassersteinEVIMovementCurve

/-! The abstract continuous minimizing movements apply to the *actual*
confined Lebesgue power entropy if common-base displacement convexity
is supplied. The hypotheses do not assume absolute continuity of
any starting law. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}

def confinedPowerEnergy (β : ℝ) (a : ProbabilityMeasure K) : ℝ := powerEntropy β (confinedLaw a)

theorem confinedPowerEnergy_bounds {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hK : IsCompact K) (a : ProbabilityMeasure K) :
    -((volume : Measure (Coord q)).real K)^(1-β) ≤ confinedPowerEnergy β a ∧
      confinedPowerEnergy β a ≤ 0 := by
  have em : MeasurableEmbedding (Subtype.val : K → Coord q) := .subtype_coe hK.measurableSet
  let v : Measure (Coord q) := volume.restrict K
  letI : IsFiniteMeasure v := ⟨by
    rw [show v = _ from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hK.measure_lt_top⟩
  have h0 : confinedLaw a Kᶜ = 0 := by
    rw [confinedLaw,em.map_apply,show Subtype.val ⁻¹' Kᶜ = (∅ : Set K) by ext x; simp,measure_empty]
  have eq : -confinedPowerEnergy β a = cellAffinityReal β (confinedLaw a) v univ :=
    negative_powerEntropy_on_compact_reference b0 b1 _ hK h0
  have bound := cellAffinityReal_le b0 b1 (confinedLaw a) v univ
  have ref : v.real univ = (volume : Measure (Coord q)).real K := by
    simp only [v,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  unfold cellWeight at bound
  rw [measureReal_def,measure_univ,ENNReal.toReal_one,Real.one_rpow,one_mul,ref,← eq] at bound
  have nonneg : 0 ≤ cellAffinityReal β (confinedLaw a) v univ := ENNReal.toReal_nonneg
  rw [← eq] at nonneg
  exact ⟨by linarith,by linarith⟩

theorem confined_power_movement_from_common_base_convexity {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hK : IsCompact K) (nK : K.Nonempty)
    (gc : @HasCommonBaseSquaredConvexity (ProbabilityMeasure K) (confinedWassersteinMetric hK nK)
      (confinedPowerEnergy β)) (a : ProbabilityMeasure K) :
    ∃ S : Set.Ici (0:ℝ) → ProbabilityMeasure K, Continuous S ∧
      S ⟨0,mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)⟩ = a ∧
      (∀ t s, confinedProbabilityDist (S t) (S s)^2 ≤
        2*((volume : Measure (Coord q)).real K)^(1-β)*|(t:ℝ)-(s:ℝ)|) ∧
      ∀ (t : Set.Ici (0:ℝ)) (h : ℕ → ℝ), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        ∀ (x : ℕ → ℕ → ProbabilityMeasure K), (∀ n, x n 0 = a) →
          (∀ n i, @IsEntropyResolvent (ProbabilityMeasure K) (confinedWassersteinMetric hK nK)
            (confinedPowerEnergy β) (h n) (x n i) (x n (i+1))) →
          ∀ (I : ℕ → ℕ), Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 (t:ℝ)) →
            Tendsto (fun n ↦ x n (I n)) atTop (𝓝 (S t)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace (ProbabilityMeasure K) := compactSpace_weak_probability
  letI : MetricSpace (ProbabilityMeasure K) := confinedWassersteinMetric hK nK
  let R := ((volume : Measure (Coord q)).real K)^(1-β)
  have R0 : 0 ≤ R := Real.rpow_nonneg measureReal_nonneg _
  have lower : BddBelow (range (confinedPowerEnergy (K:=K) β)) := by
    refine ⟨-R,?_⟩
    rintro _ ⟨b,rfl⟩
    exact (confinedPowerEnergy_bounds b0 b1 hK b).1
  have spread (u v : ProbabilityMeasure K) : confinedPowerEnergy β u-confinedPowerEnergy β v ≤ R := by
    have A := (confinedPowerEnergy_bounds b0 b1 hK u).2
    have B := (confinedPowerEnergy_bounds b0 b1 hK v).1
    change -R ≤ confinedPowerEnergy β v at B
    linarith
  have ls : LowerSemicontinuous (confinedPowerEnergy (K:=K) β) :=
    confined_powerEntropy_lowerSemicontinuous b0 b1 hK
  obtain ⟨S,sc,sz,sb,conv⟩ := entropy_minimizing_movement_curve gc ls lower R0 spread a
  exact ⟨S,sc,sz,sb,conv⟩

#print axioms confinedPowerEnergy_bounds
#print axioms confined_power_movement_from_common_base_convexity
end
end WassersteinHarmonicMapUniqueness
