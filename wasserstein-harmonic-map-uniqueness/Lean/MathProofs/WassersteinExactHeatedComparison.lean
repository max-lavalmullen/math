import MathProofs.WassersteinGaussianHeatedAdmissible
import MathProofs.WassersteinConvexTargetCompetitor

/-! The observed Gaussian kinetic action, not the raw latent action,
bounds a confined competitor with a fixed boundary collar. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def InteriorKineticMinimum {d q : ℕ} (Ω : Set (Coord d)) (D : Set (Coord q))
    (κ : Kernel (Coord d) (Coord q)) : Prop :=
  ∀ η : Kernel (Coord d) (Coord q), IsMarkovKernel η → (∀ x, η x Dᶜ = 0) →
    (∃ K : Set (Coord d), IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, η x = κ x) →
    dirichletEnergy Ω κ ≤ dirichletEnergy Ω η

theorem exact_heated_action_competitor {d q : ℕ} {Ω : Set (Coord d)} {D : Set (Coord q)}
    (hn : D.Nonempty) (hD : IsCompact D) (cD : Convex ℝ D)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    (hκ : ∀ x, κ x Dᶜ = 0) {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (mv : ∀ i, Measurable (v i))
    {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x)
    (hbc : HasCompactSupport b) :
    ∃ η : Kernel (Coord d) (Coord q), IsMarkovKernel η ∧
      (∀ x, η x Dᶜ = 0) ∧ (∀ x, b x = 0 → η x = κ x) ∧
      dirichletEnergy Ω η ≤ kineticAction Ω (latentHeatKernel b κ (heatNoise q 1))
        (gaussianHeatedVelocity b κ v) := by
  let ν := heatNoise q 1
  letI : IsProbabilityMeasure ν := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  let k := latentHeatKernel b κ ν
  letI : IsMarkovKernel k := latentHeatKernel_markov hb.continuous.measurable κ ν
  haveI : IsFiniteMeasure (phaseMeasure Ω k) := by
    rw [latentHeatKernel_phase_map hb.continuous.measurable κ ν]
    infer_instance
  have hl := gaussianHeatedVelocity_admissible hb hb0 hbc hv hD
    (Eventually.of_forall hκ) mv
  obtain ⟨P,cP,hP,fixP,hmD,hfix,w,hw,hW⟩ :=
    convex_target_projection_competitor hn hD cD (κ:=k) hl
  refine ⟨k.map P,Kernel.IsMarkovKernel.map _ cP.measurable,hmD,?_ ,
    (dirichletEnergy_le_action hw).trans hW⟩
  intro x hx
  have e : k x = κ x := latentHeatKernel_apply_zero hb.continuous.measurable κ ν x hx
  exact (hfix x (by rw [e]; exact hκ x)).trans e

theorem interior_minimum_le_exact_heated_action {d q : ℕ} {Ω : Set (Coord d)} {D : Set (Coord q)}
    (hn : D.Nonempty) (hD : IsCompact D) (cD : Convex ℝ D)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    (hκ : ∀ x, κ x Dᶜ = 0) (hMin : InteriorKineticMinimum Ω D κ)
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (hvMin : kineticAction Ω κ v = dirichletEnergy Ω κ)
    (mv : ∀ i, Measurable (v i))
    {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x)
    (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ Ω) :
    kineticAction Ω κ v ≤ kineticAction Ω (latentHeatKernel b κ (heatNoise q 1))
      (gaussianHeatedVelocity b κ v) := by
  obtain ⟨η,mη,sη,eη,E⟩ := exact_heated_action_competitor hn hD cD hκ hv mv hb hb0 hbc
  rw [hvMin]
  exact (hMin η mη sη ⟨tsupport b,hbc.isCompact,hbs,fun x hx ↦
    eη x (image_eq_zero_of_notMem_tsupport hx)⟩).trans E

#print axioms exact_heated_action_competitor
#print axioms interior_minimum_le_exact_heated_action
end
end WassersteinHarmonicMapUniqueness
