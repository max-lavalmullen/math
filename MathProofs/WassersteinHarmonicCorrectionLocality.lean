import MathProofs.WassersteinCorrectedLiftInteriorLimit
import MathProofs.WassersteinBoundedSmoothGraphApprox

/-! A change of extension outside the source does not change the
Dirichlet correction or its canonical harmonic representative inside. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "A" => (zeroDirichletGraph (Set.univ : Set E))

theorem ambient_harmonic_correction_local {Ω : Set E} (hΩ : MeasurableSet Ω)
    (u w : A) (a : zeroDirichletGraph Ω)
    (eg : (⇑u.val.2) =ᵐ[(ℒ).restrict Ω] (⇑w.val.2)) :
    AmbientHarmonicCorrection u a ↔ AmbientHarmonicCorrection w a := by
  have Q (b : zeroDirichletGraph Ω) :
      inner ℝ (u.val.2+a.val.2) b.val.2 = inner ℝ (w.val.2+a.val.2) b.val.2 := by
    rw [L2.inner_def,L2.inner_def]
    have P (G : Lp E 2 ℒ) :
        (∫ x in Ω, inner ℝ (G x) (b.val.2 x)) = ∫ x, inner ℝ (G x) (b.val.2 x) := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      apply (ae_restrict_iff' hΩ.compl).mp
      exact (zeroDirichletGraph_zero_outside hΩ b).2.mono
        (fun x hx ↦ by rw [hx,inner_zero_right])
    rw [← P (u.val.2+a.val.2), ← P (w.val.2+a.val.2)]
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_add u.val.2 a.val.2),
      ae_mono Measure.restrict_le_self (Lp.coeFn_add w.val.2 a.val.2),eg] with x hu hw h
    change (u.val.2+a.val.2) x = u.val.2 x + a.val.2 x at hu
    change (w.val.2+a.val.2) x = w.val.2 x + a.val.2 x at hw
    rw [hu,hw,h]
  exact ⟨fun h b ↦ (Q b).symm.trans (h b),fun h b ↦ (Q b).trans (h b)⟩

theorem ambient_corrected_scalar_local {Ω : Set E}
    (u w : A) (a : zeroDirichletGraph Ω)
    (ef : (⇑u.val.1) =ᵐ[(ℒ).restrict Ω] (⇑w.val.1)) :
    (⇑(ambientCorrectedLift u a).val.1) =ᵐ[(ℒ).restrict Ω]
      (⇑(ambientCorrectedLift w a).val.1) := by
  filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_add u.val.1 a.val.1),
    ae_mono Measure.restrict_le_self (Lp.coeFn_add w.val.1 a.val.1),ef] with x hu hw h
  change (u.val.1+a.val.1) x = (w.val.1+a.val.1) x
  change (u.val.1+a.val.1) x = u.val.1 x + a.val.1 x at hu
  change (w.val.1+a.val.1) x = w.val.1 x + a.val.1 x at hw
  rw [hu,hw,h]

theorem ambient_corrected_harmonic_rep_local {Ω : Set E} (hΩ : IsOpen Ω)
    (u w : A) (a : zeroDirichletGraph Ω)
    (ef : (⇑u.val.1) =ᵐ[(ℒ).restrict Ω] (⇑w.val.1))
    {v z : E → ℝ} (hv : HarmonicOnNhd v Ω) (hz : HarmonicOnNhd z Ω)
    (av : v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift u a).val.1))
    (az : z =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift w a).val.1)) :
    EqOn v z Ω :=
  harmonic_rep_unique hΩ hv hz (av.trans ((ambient_corrected_scalar_local u w a ef).trans az.symm))

def smoothAmbientGraph {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : A :=
  ⟨smoothGraphPair hf hc, subset_closure
    (show smoothGraphPair hf hc ∈ smoothScalarGradientGraph univ from
      ⟨f,hf,hc,subset_univ _,rfl⟩)⟩

theorem bounded_smooth_harmonic_approximants {Ω : Set E} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    (u : A) {M : ℝ} (hM : 0 ≤ M) (bounded : ∀ᵐ x ∂(ℒ).restrict Ω, ‖u.val.1 x‖ ≤ M) :
    ∃ (f : ℕ → E → ℝ) (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
      (a : ℕ → zeroDirichletGraph Ω) (b : zeroDirichletGraph Ω) (v : ℕ → E → ℝ) (z : E → ℝ),
      (∀ n x, ‖f n x‖ ≤ M+1) ∧
      (∀ n, AmbientHarmonicCorrection (smoothAmbientGraph (hs n) (hc n)) (a n) ∧
        HarmonicOnNhd (v n) Ω ∧
        v n =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph (hs n) (hc n)) (a n)).val.1)) ∧
      AmbientHarmonicCorrection u b ∧ HarmonicOnNhd z Ω ∧
      z =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift u b).val.1) ∧
      (∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn v z atTop K) := by
  obtain ⟨w,f,hs,hc,ef,eg,bound,L⟩ := bounded_smooth_ambient_graph_approximation u hM bounded
  let a₀ (n : ℕ) := smoothAmbientGraph (hs n) (hc n)
  have lim : Tendsto a₀ atTop (𝓝 w) := tendsto_subtype_rng.mpr L
  obtain ⟨a,b,v,z,ha,hz,_,hl⟩ := ambient_harmonic_corrections_classical_limit hΩ hR sub hd lim
  exact ⟨f,hs,hc,a,b,v,z,bound,ha,
    (ambient_harmonic_correction_local hΩ.measurableSet w u b eg).mp hz.1,
    hz.2.1,hz.2.2.trans (ambient_corrected_scalar_local w u b ef),hl⟩

#print axioms bounded_smooth_harmonic_approximants
#print axioms ambient_harmonic_correction_local
#print axioms ambient_corrected_scalar_local
#print axioms ambient_corrected_harmonic_rep_local
end
end WassersteinHarmonicMapUniqueness
