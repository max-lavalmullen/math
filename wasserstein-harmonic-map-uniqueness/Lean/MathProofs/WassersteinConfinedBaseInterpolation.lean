import MathProofs.WassersteinConfinedBaseTriple

/-! Interpolating an optimal common-base triple discharges the full
squared-distance side of the resolvent convexity condition. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q

def tripleInterpolate (cK : Convex ℝ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (z : ConfinedTriple K) : K :=
  ⟨(1-t) • (tripleLeft z).val + t • (tripleRight z).val,
    cK (tripleLeft z).property (tripleRight z).property (sub_nonneg.mpr ht.2) ht.1 (by ring)⟩

theorem tripleInterpolate_cont (cK : Convex ℝ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (tripleInterpolate cK ht) := by
  apply Continuous.subtype_mk
  exact (continuous_const.smul (continuous_subtype_val.comp tripleLeft_continuous)).add
    (continuous_const.smul (continuous_subtype_val.comp tripleRight_continuous))

def tripleInterpolatedLaw (p : ProbabilityMeasure (ConfinedTriple K)) (cK : Convex ℝ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ProbabilityMeasure K :=
  tripleMarginal p (tripleInterpolate cK ht) (tripleInterpolate_cont cK ht)

theorem tripleInterpolatedLaw_cont (cK : Convex ℝ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (fun p : ProbabilityMeasure (ConfinedTriple K) ↦ tripleInterpolatedLaw p cK ht) :=
  tripleMarginal_cont (tripleInterpolate cK ht) (tripleInterpolate_cont cK ht)

theorem coordQuad_mix_identity (a x y : Y) (t : ℝ) :
    coordQuad a ((1-t) • x+t • y) + t*(1-t)*coordQuad x y =
      (1-t)*coordQuad x a+t*coordQuad a y := by
  unfold coordQuad
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem tripleQuad_mix_identity (hK : IsCompact K) (p : ProbabilityMeasure (ConfinedTriple K))
    (cK : Convex ℝ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    tripleQuad p tripleBase (tripleInterpolate cK ht) + t*(1-t)*tripleQuad p tripleLeft tripleRight =
      (1-t)*tripleQuad p tripleLeft tripleBase + t*tripleQuad p tripleBase tripleRight := by
  let μ := (p : Measure (ConfinedTriple K))
  let a (z : ConfinedTriple K) := coordQuad (tripleBase z).val (tripleInterpolate cK ht z).val
  let b (z : ConfinedTriple K) := coordQuad (tripleLeft z).val (tripleRight z).val
  let f (z : ConfinedTriple K) := coordQuad (tripleLeft z).val (tripleBase z).val
  let g (z : ConfinedTriple K) := coordQuad (tripleBase z).val (tripleRight z).val
  have ai : Integrable a μ := tripleQuad_integrable hK p tripleBase_continuous (tripleInterpolate_cont cK ht)
  have bi : Integrable b μ := tripleQuad_integrable hK p tripleLeft_continuous tripleRight_continuous
  have fi : Integrable f μ := tripleQuad_integrable hK p tripleLeft_continuous tripleBase_continuous
  have gi : Integrable g μ := tripleQuad_integrable hK p tripleBase_continuous tripleRight_continuous
  have eq : (∫ z, a z+(t*(1-t))*b z ∂μ) = ∫ z,(1-t)*f z+t*g z ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ coordQuad_mix_identity (tripleBase z).val (tripleLeft z).val (tripleRight z).val t
  rw [integral_add ai (bi.const_mul _),integral_add (fi.const_mul _) (gi.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at eq
  exact eq

theorem confinedProbabilityDist_cont (hK : IsCompact K) (k0 : K.Nonempty) :
    Continuous (fun p : ProbabilityMeasure K × ProbabilityMeasure K ↦ confinedProbabilityDist p.1 p.2) := by
  letI : MetricSpace (ProbabilityMeasure K) := confinedWassersteinMetric hK k0
  exact continuous_dist

theorem confinedProbabilityDist_comm (hK : IsCompact K) (k0 : K.Nonempty) (a b : ProbabilityMeasure K) :
    confinedProbabilityDist a b = confinedProbabilityDist b a := by
  letI : MetricSpace (ProbabilityMeasure K) := confinedWassersteinMetric hK k0
  exact dist_comm a b

theorem optimal_common_base_triple_mix_dist (hK : IsCompact K) (k0 : K.Nonempty)
    {p : ProbabilityMeasure (ConfinedTriple K)} {a x y : ProbabilityMeasure K}
    (H : OptimalCommonBaseTriple p a x y) (cK : Convex ℝ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    confinedProbabilityDist a (tripleInterpolatedLaw p cK ht)^2 ≤
      (1-t)*confinedProbabilityDist a x ^ 2 + t*confinedProbabilityDist a y ^ 2 -
        t*(1-t)*confinedProbabilityDist x y ^ 2 := by
  obtain ⟨ha,hx,hy,hl,hr⟩ := H
  have A := tripleMarginal_dist_sq_le hK p tripleBase_continuous (tripleInterpolate_cont cK ht)
  rw [ha] at A
  have B := tripleMarginal_dist_sq_le hK p tripleLeft_continuous tripleRight_continuous
  rw [hx,hy] at B
  have I := tripleQuad_mix_identity hK p cK ht
  rw [hl,hr,confinedProbabilityDist_comm hK k0 x a] at I
  have Z := mul_le_mul_of_nonneg_left B (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  change confinedProbabilityDist a (tripleInterpolatedLaw p cK ht)^2 ≤ _ at A
  linarith only [I,A,Z]

#print axioms tripleInterpolate_cont
#print axioms tripleInterpolatedLaw_cont
#print axioms coordQuad_mix_identity
#print axioms tripleQuad_mix_identity
#print axioms confinedProbabilityDist_cont
#print axioms optimal_common_base_triple_mix_dist
end
end WassersteinHarmonicMapUniqueness
