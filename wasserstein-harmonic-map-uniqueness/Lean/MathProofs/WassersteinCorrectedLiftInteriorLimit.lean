import MathProofs.WassersteinHarmonicInteriorStability
import MathProofs.WassersteinHarmonicCorrectionStability
import MathProofs.WassersteinHarmonicLiftTrace

/-! The paper's passage from strong ambient graph convergence of extensions
to pointwise interior convergence of their Dirichlet harmonic replacements. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "A" => (zeroDirichletGraph (Set.univ : Set E))

def AmbientHarmonicCorrection {Ω : Set E} (u : A) (a : zeroDirichletGraph Ω) : Prop :=
  ∀ b : zeroDirichletGraph Ω, inner ℝ (u.val.2+a.val.2) b.val.2 = 0

theorem ambient_harmonic_correction_classical {Ω : Set E} (hΩ : IsOpen Ω)
    {u : A} {a : zeroDirichletGraph Ω} (ha : AmbientHarmonicCorrection u a) :
    ∃ v : E → ℝ, HarmonicOnNhd v Ω ∧
      v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift u a).val.1) ∧
      HasInteriorRadialFormula Ω (ambientCorrectedLift u a).val.1 v := by
  apply actual_graph_harmonic_representative hΩ
  intro b
  have hz : ∀ᵐ x ∂ℒ, x ∉ Ω →
      inner ℝ ((ambientCorrectedLift u a).val.2 x) (b.val.2 x) = 0 := by
    apply (ae_restrict_iff' hΩ.measurableSet.compl).mp
    exact (zeroDirichletGraph_zero_outside hΩ.measurableSet b).2.mono fun x hx ↦ by
      rw [hx,inner_zero_right]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz, ← L2.inner_def]
  exact ha b

theorem ambient_harmonic_corrections_classical_limit {Ω : Set E} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {I : Type*} {l : Filter I} {u : I → A} {w : A} (lim : Tendsto u l (𝓝 w)) :
    ∃ (a : I → zeroDirichletGraph Ω) (b : zeroDirichletGraph Ω)
      (v : I → E → ℝ) (z : E → ℝ),
      (∀ i, AmbientHarmonicCorrection (u i) (a i) ∧ HarmonicOnNhd (v i) Ω ∧
        v i =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (u i) (a i)).val.1)) ∧
      (AmbientHarmonicCorrection w b ∧ HarmonicOnNhd z Ω ∧
        z =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift w b).val.1)) ∧
      Tendsto (fun i ↦ (ambientCorrectedLift (u i) (a i)).val) l
        (𝓝 (ambientCorrectedLift w b).val) ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn v z l K := by
  have hex (q : A) : ∃ a : zeroDirichletGraph Ω, AmbientHarmonicCorrection q a := by
    obtain ⟨a,ha,_⟩ := euclidean_harmonic_correction hR sub hd q.val.2
    exact ⟨a,fun c ↦ by simpa only [L2.inner_def] using ha c⟩
  choose a ha using fun i ↦ hex (u i)
  obtain ⟨b,hb⟩ := hex w
  choose v h using fun i ↦ ambient_harmonic_correction_classical hΩ (ha i)
  obtain ⟨z,hz,ez,fz⟩ := ambient_harmonic_correction_classical hΩ hb
  have ulim : Tendsto (fun i ↦ (u i).val) l (𝓝 w.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp lim
  have L := euclidean_harmonic_lift_tendsto hR sub hd ulim a b ha hb
  have M : Tendsto (fun i ↦ (ambientCorrectedLift (u i) (a i)).val.1) l
      (𝓝 (ambientCorrectedLift w b).val.1) :=
    continuous_fst.continuousAt.tendsto.comp L
  exact ⟨a,b,v,z,fun i ↦ ⟨ha i,(h i).1,(h i).2.1⟩,⟨hb,hz,ez⟩,L,
    fun K subK cK ↦ harmonic_rep_compact_uniform_tendsto hΩ cK subK M
      (fun i ↦ (h i).2.2) fz⟩

#print axioms ambient_harmonic_correction_classical
#print axioms ambient_harmonic_corrections_classical_limit
end
end WassersteinHarmonicMapUniqueness
