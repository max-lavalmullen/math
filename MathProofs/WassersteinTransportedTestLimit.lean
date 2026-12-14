import MathProofs.WassersteinPhaseHilbertTransport
import MathProofs.WassersteinL2TestConvergence

/-! Converging measurable target maps carry the compact-test constraints
to strongly converging vectors on the unchanged finite latent phase law. -/
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ} {Ω : Set (Coord d)} {ρ : Measure (Phase d q)} [IsFiniteMeasure ρ]
    {S : ℕ → Phase d q → Phase d q} {S₀ : Phase d q → Phase d q}
    {ν : ℕ → Measure (Phase d q)} {ν₀ : Measure (Phase d q)}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure ν₀]

set_option maxHeartbeats 500000 in
theorem transported_weak_test_tendsto
    (hs : ∀ n, MeasurePreserving (S n) ρ (ν n))
    (h₀ : MeasurePreserving S₀ ρ ν₀)
    (h : ∀ z, Tendsto (fun n ↦ S n z) atTop (𝓝 (S₀ z))) (t : WeakTest Ω q) :
    Tendsto (fun n ↦ phaseFieldPull (hs n) (weakTestRepresenter (ν := ν n) t)) atTop
      (𝓝 (phaseFieldPull h₀ (weakTestRepresenter (ν := ν₀) t))) := by
  let F (n : ℕ) (k : Fin d × Fin q) :=
    velocityPullback (hs n) (weakTestRepresenter (ν := ν n) t k)
  let G (k : Fin d × Fin q) := velocityPullback h₀ (weakTestRepresenter (ν := ν₀) t k)
  change Tendsto (fun n ↦ WithLp.toLp 2 (F n)) atTop (𝓝 (WithLp.toLp 2 G))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin q ↦ Lp ℝ 2 ρ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases H : k.1 = t.i
  · let p : Phase d q := (0,Pi.single k.2 1)
    let f (z : Phase d q) := fderiv ℝ t.ψ z p
    have c : Continuous f := (ContinuousLinearMap.apply ℝ ℝ p).continuous.comp
      (t.smooth.continuous_fderiv (by simp))
    obtain ⟨B,hB⟩ := (t.compact.fderiv_apply ℝ p).exists_bound_of_continuous c
    have hn (n : ℕ) : MemLp f 2 (ν n) := directionalTest_memLp (ν n) t.ψ t.smooth t.compact p
    have hg : MemLp f 2 ν₀ := directionalTest_memLp ν₀ t.ψ t.smooth t.compact p
    have e (n : ℕ) : F n k = ((hn n).comp_measurePreserving (hs n)).toLp (f ∘ S n) := by
      change velocityPullback (hs n) (ite (k.1=t.i) ((hn n).toLp f) 0) = _
      rw [if_pos H]
      exact Lp.toLp_compMeasurePreserving (hn n) (hs n)
    have e₀ : G k = (hg.comp_measurePreserving h₀).toLp (f ∘ S₀) := by
      change velocityPullback h₀ (ite (k.1=t.i) (hg.toLp f) 0) = _
      rw [if_pos H]
      exact Lp.toLp_compMeasurePreserving hg h₀
    simp_rw [e,e₀]
    exact bounded_toLp_two_tendsto (fun n ↦ (hn n).comp_measurePreserving (hs n))
      (hg.comp_measurePreserving h₀) ((norm_nonneg _).trans (hB 0))
      (fun n x ↦ hB (S n x)) (fun x ↦ hB (S₀ x)) (fun x ↦ c.continuousAt.tendsto.comp (h x))
  · have e (n : ℕ) : F n k = 0 := by
      change velocityPullback (hs n) (ite (k.1=t.i) _ (0 : Lp ℝ 2 (ν n))) = 0
      rw [if_neg H,map_zero]
    have e₀ : G k = 0 := by
      change velocityPullback h₀ (ite (k.1=t.i) _ (0 : Lp ℝ 2 ν₀)) = 0
      rw [if_neg H,map_zero]
    simp_rw [e,e₀]
    exact tendsto_const_nhds

theorem transported_weak_rhs_tendsto
    (hs : ∀ n, MeasurePreserving (S n) ρ (ν n))
    (h₀ : MeasurePreserving S₀ ρ ν₀)
    (h : ∀ z, Tendsto (fun n ↦ S n z) atTop (𝓝 (S₀ z))) (t : WeakTest Ω q) :
    Tendsto (fun n ↦ weakFieldRhs (ν n) t) atTop (𝓝 (weakFieldRhs ν₀ t)) := by
  let p : Phase d q := (Pi.single t.i 1,0)
  let f (z : Phase d q) := fderiv ℝ t.ψ z p
  have c : Continuous f := (ContinuousLinearMap.apply ℝ ℝ p).continuous.comp
    (t.smooth.continuous_fderiv (by simp))
  obtain ⟨B,hB⟩ := (t.compact.fderiv_apply ℝ p).exists_bound_of_continuous c
  have T := tendsto_integral_of_dominated_convergence (μ := ρ) (fun _ ↦ B)
    (fun n ↦ c.aestronglyMeasurable.comp_quasiMeasurePreserving (hs n).quasiMeasurePreserving)
    (integrable_const _) (fun n ↦ Eventually.of_forall (fun z ↦ hB (S n z)))
    (Eventually.of_forall (fun z ↦ c.continuousAt.tendsto.comp (h z)))
  have Eq (n : ℕ) : (∫ z, f (S n z) ∂ρ) = ∫ z, f z ∂ν n := by
    have J := integral_map (μ := ρ) (hs n).measurable.aemeasurable (f := f) c.aestronglyMeasurable
    rw [(hs n).map_eq] at J
    exact J.symm
  have Eq₀ : (∫ z, f (S₀ z) ∂ρ) = ∫ z, f z ∂ν₀ := by
    have J := integral_map (μ := ρ) h₀.measurable.aemeasurable (f := f) c.aestronglyMeasurable
    rw [h₀.map_eq] at J
    exact J.symm
  have T' : Tendsto (fun n ↦ ∫ z, f (S n z) ∂ρ) atTop (𝓝 (∫ z, f (S₀ z) ∂ρ)) := T
  simp_rw [Eq,Eq₀] at T'
  exact T'.neg

#print axioms transported_weak_test_tendsto
#print axioms transported_weak_rhs_tendsto
end
end WassersteinHarmonicMapUniqueness
