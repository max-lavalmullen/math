import MathProofs.WassersteinTimeMollificationLimit
import MathProofs.WassersteinShrinkingNormalizedBumps

/-! Extend the exact interior unit-speed energy estimate to both plaque
endpoints. The original action is integrable and nonnegative. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1200000
variable {q : ℕ} {K : Set (Coord q)}

theorem confined_closed_segment_upper {s : ℝ} (hK : IsCompact K) (neK : K.Nonempty)
    {β : ℝ → ProbabilityMeasure K} (cβ : ContinuousOn β (Icc 0 s))
    {A : ℝ → ℝ} (iA : Integrable A volume) (A0 : ∀ t, 0 ≤ A t)
    (interior : ∀ a b : ℝ, a ≤ b → 0 < a → b < s →
      wassersteinSquared (confinedLaw (β a)) (confinedLaw (β b)) ≤
        ENNReal.ofReal ((b-a)*(∫ t in Ioc a b, A t))) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s →
      wassersteinSquared (confinedLaw (β a)) (confinedLaw (β b)) ≤
        ENNReal.ofReal ((b-a)*(∫ t in Ioc a b, A t)) := by
  intro a b ha ab hb
  rcases ab.eq_or_lt with rfl | ab
  · rw [confined_wassersteinSquared_eq_ofReal hK,sub_self,zero_mul]
    letI : MetricSpace (ProbabilityMeasure K) := confinedWassersteinMetric hK neK
    change ENNReal.ofReal (dist (β a) (β a)^2) ≤ _
    simp
  let θ := regularizationRadius (1/4)
  let u (n : ℕ) := a+θ n*(b-a)
  let v (n : ℕ) := b-θ n*(b-a)
  have x (n : ℕ) : 0 < θ n*(b-a) := mul_pos (regularizationRadius_pos (by norm_num) n) (sub_pos.mpr ab)
  have y (n : ℕ) : θ n*(b-a) ≤ (b-a)/4 := by
    have t : θ n ≤ 1/4 := regularizationRadius_le (by norm_num) n
    linarith [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr ab.le)]
  have norder (n : ℕ) : a ≤ u n ∧ u n ≤ v n ∧ v n ≤ b := by
    dsimp [u,v]
    exact ⟨by linarith [x n],by linarith [y n],by linarith [x n]⟩
  have t0 (n : ℕ) : 0 < u n := by dsimp [u]; linarith [x n]
  have ts (n : ℕ) : v n < s := by dsimp [v]; linarith [x n]
  have dt := (regularizationRadius_tendsto (1/4)).mul_const (b-a)
  have dt0 : Tendsto (fun n ↦ θ n*(b-a)) atTop (𝓝 0) := by simpa only [zero_mul] using dt
  have uL : Tendsto u atTop (𝓝 a) := by simpa only [add_zero] using dt0.const_add a
  have vL : Tendsto v atTop (𝓝 b) := by simpa only [sub_zero] using tendsto_const_nhds.sub dt0
  have uL' : Tendsto u atTop (𝓝[Icc 0 s] a) := tendsto_nhdsWithin_iff.mpr
    ⟨uL,Eventually.of_forall fun n ↦ ⟨(t0 n).le,((norder n).2.1.trans_lt (ts n)).le⟩⟩
  have vL' : Tendsto v atTop (𝓝[Icc 0 s] b) := tendsto_nhdsWithin_iff.mpr
    ⟨vL,Eventually.of_forall fun n ↦ ⟨(t0 n).le.trans (norder n).2.1,(ts n).le⟩⟩
  have L := confined_squared_distance_tendsto_of_weak hK neK
    ((cβ a ⟨ha,ab.le.trans hb⟩).tendsto.comp uL')
    ((cβ b ⟨ha.trans ab.le,hb⟩).tendsto.comp vL')
  rw [confined_wassersteinSquared_eq_ofReal hK]
  apply le_of_tendsto_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp L)
    tendsto_const_nhds
  refine Eventually.of_forall fun n ↦ ?_
  change ENNReal.ofReal (confinedProbabilityDist (β (u n)) (β (v n))^2) ≤ _
  rw [← confined_wassersteinSquared_eq_ofReal hK]
  refine (interior (u n) (v n) (norder n).2.1 (t0 n) (ts n)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have m : Ioc (u n) (v n) ⊆ Ioc a b := fun t ht ↦
    ⟨(norder n).1.trans_lt ht.1,ht.2.trans (norder n).2.2⟩
  have Amono : (∫ t in Ioc (u n) (v n), A t) ≤ ∫ t in Ioc a b, A t :=
    setIntegral_mono_set iA.integrableOn (ae_of_all _ A0) (ae_of_all _ m)
  refine mul_le_mul ?_ Amono (integral_nonneg A0) (sub_nonneg.mpr ab.le)
  linarith [(norder n).1,(norder n).2.2]

#print axioms confined_closed_segment_upper
end
end WassersteinHarmonicMapUniqueness
