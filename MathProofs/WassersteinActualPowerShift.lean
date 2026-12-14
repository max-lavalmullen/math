import MathProofs.WassersteinActualShiftComparison
import MathProofs.WassersteinConfinedActualJacobian

/-! Use the actual manuscript power entropy, including singular
starting laws, with one EVI semigroup for every positive shift. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2000000
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "ℒ" => (volume : Measure E)

theorem actual_manuscript_power_flow_weak_comparison {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ] (finE : dirichletEnergy Ω κ < ⊤)
    (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    (a : E → P)
    (law : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x)) :
    let Ent := confinedPowerEnergy (K:=K) (confinedManuscriptβ q)
    ∃ S : ℝ → P → P,
      (∀ z, Continuous (fun t ↦ S t z)) ∧ (∀ z, S 0 z = z) ∧
      IntegratedEVI (fun x y ↦ confinedProbabilityDist x y ^ 2) Ent S ∧
      (∀ r ≥ (0:ℝ), ∀ x y, confinedProbabilityDist (S r x) (S r y) ≤ confinedProbabilityDist x y) ∧
      (∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x)) ∧
      (∀ x, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0)) ∧
      ∀ (δ : ℝ), 0 < δ → ∀ (φ : E → ℝ) (C : ℝ), 0 ≤ C →
        (∀ x ∈ euclidSourceDomain Ω, 0 ≤ φ x) →
        (∀ x ∈ euclidSourceDomain Ω, ‖φ x‖ ≤ C) →
        Measurable φ → MemLp φ 2 ℒ →
        ∀ (G : E → E), MemLp G 2 ℒ →
        (∀ z : E, weakDirectionalDerivative ℒ (euclidSourceDomain Ω) z φ (directionGrad G z)) →
        ∃ (η : Kernel X Y) (v : E → P) (f : E → ℝ) (H : E → E),
          IsMarkovKernel η ∧ Measurable v ∧ Measurable f ∧ MemLp f 2 ℒ ∧ MemLp H 2 ℒ ∧
          (∀ x ∈ euclidSourceDomain Ω, v x = S (δ+φ x) (a x) ∧
            euclidSourceKernel η x = confinedLaw (v x) ∧ f x = Ent (v x)) ∧
          (∀ z : E, weakDirectionalDerivative ℒ (euclidSourceDomain Ω) z f (directionGrad H z)) ∧
          dirichletEnergy Ω η < ⊤ ∧
          (dirichletEnergy Ω η).toReal+(∫ x in euclidSourceDomain Ω, inner ℝ (G x) (H x)) ≤
            (dirichletEnergy Ω κ).toReal := by
  let β := confinedManuscriptβ q
  let Ent := confinedPowerEnergy (K:=K) β
  obtain ⟨S,cs,zs,evi,contr,sg,dec⟩ := confined_manuscript_EVI_semigroup hq hK neK cK
  obtain ⟨b0,b1,_⟩ := confinedManuscriptβ_bounds hq
  let R := ((volume : Measure Y).real K)^(1-β)
  have r0 : 0 ≤ R := Real.rpow_nonneg measureReal_nonneg _
  have eBound (z : P) : -R ≤ Ent z ∧ Ent z ≤ 0 := confinedPowerEnergy_bounds b0 b1 hK z
  have osc (x y : P) : Ent x-Ent y ≤ R := by linarith [(eBound x).2,(eBound y).1]
  have eb (x : P) : ‖Ent x‖ ≤ R := by
    rw [Real.norm_of_nonpos (eBound x).2]
    linarith [(eBound x).1]
  refine ⟨S,cs,zs,evi,contr,sg,dec,?_⟩
  intro δ δ0 φ C c0 φn φb mφ iφ G iG dφ
  exact actual_positive_time_shift_weak_comparison oΩ bΩ ch finE hK neK a law cs evi
    (confined_powerEntropy_lowerSemicontinuous b0 b1 hK) dec contr sg r0 r0 c0
    osc eb δ0 φn φb mφ iφ iG dφ

#print axioms actual_manuscript_power_flow_weak_comparison
end
end WassersteinHarmonicMapUniqueness
