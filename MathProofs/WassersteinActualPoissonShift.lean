import MathProofs.WassersteinPoissonTime
import MathProofs.WassersteinActualPowerShift
import MathProofs.WassersteinPoissonEnergyJoin
import MathProofs.WassersteinCorrectedLiftInteriorLimit

/-! The actual positive power-entropy shift tested against the weak
Poisson solution, with its genuine weak and classical harmonic lift. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2300000
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "ℒ" => (volume : Measure E)
local notation "A₀" => (zeroDirichletGraph (Set.univ : Set E))

theorem actual_positive_poisson_shift_comparison {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {R : ℝ} (r0 : 0 ≤ R) (sub : euclidSourceDomain Ω ⊆ Metric.closedBall 0 R)
    {κ : Kernel X Y} [IsMarkovKernel κ] (finE : dirichletEnergy Ω κ < ⊤)
    (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    (a : E → P)
    (law : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    {ψ : E → ℝ} (ms : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ) (ps : ∀ x, 0 ≤ ψ x) :
    let D := euclidSourceDomain Ω
    let Ent := confinedPowerEnergy (K:=K) (confinedManuscriptβ q)
    ∃ (S : ℝ → P → P) (ξ : zeroDirichletGraph D) (φ₀ : E → ℝ),
      Measurable φ₀ ∧ φ₀ =ᵐ[ℒ] (⇑ξ.val.1) ∧ (∀ x, 0 ≤ φ₀ x) ∧
      (∀ z, Continuous (fun t ↦ S t z)) ∧ (∀ z, S 0 z = z) ∧
      IntegratedEVI (fun x y ↦ confinedProbabilityDist x y ^ 2) Ent S ∧
      (∀ r ≥ (0:ℝ), ∀ x y, confinedProbabilityDist (S r x) (S r y) ≤ confinedProbabilityDist x y) ∧
      (∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x)) ∧
      (∀ x, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0)) ∧
      (∀ z : zeroDirichletGraph D, (∫ x : E, inner ℝ (ξ.val.2 x) (z.val.2 x)) =
        ∫ x : E, ψ x * z.val.1 x) ∧
      ∀ ell ≥ (0:ℝ), ∃ φ : E → ℝ,
        (∀ x, φ x = ell*φ₀ x) ∧ Measurable φ ∧ φ =ᵐ[ℒ] (⇑((ell • ξ).val.1)) ∧ (∀ x, 0 ≤ φ x) ∧
        ∀ δ > (0:ℝ), ∃ (η : Kernel X Y) (v : E → P) (f : E → ℝ) (H : E → E)
          (u : A₀) (c : zeroDirichletGraph D) (h : E → ℝ),
          IsMarkovKernel η ∧ Measurable v ∧ Measurable f ∧ MemLp f 2 ℒ ∧ MemLp H 2 ℒ ∧
          (∀ x ∈ D, v x = S (δ+φ x) (a x) ∧
            euclidSourceKernel η x = confinedLaw (v x) ∧ f x = Ent (v x)) ∧
          (∀ z : E, weakDirectionalDerivative ℒ D z f (directionGrad H z)) ∧
          (⇑u.val.1) =ᵐ[(ℒ).restrict D] f ∧ (⇑u.val.2) =ᵐ[(ℒ).restrict D] H ∧
          AmbientHarmonicCorrection u c ∧ HarmonicOnNhd h D ∧
          h =ᵐ[(ℒ).restrict D] (⇑(ambientCorrectedLift u c).val.1) ∧
          dirichletEnergy Ω η < ⊤ ∧
          (dirichletEnergy Ω η).toReal+ell*(∫ x in D, ψ x*(f x-h x)) ≤
            (dirichletEnergy Ω κ).toReal := by
  let D := euclidSourceDomain Ω
  have oD := euclidSourceDomain_open oΩ
  obtain ⟨F,ξ,C,eF,c0,weak,time⟩ := bounded_poisson_test_time oD r0 sub ms cp ps
  obtain ⟨S,cs,zs,evi,ct,sg,dec,shift⟩ :=
    actual_manuscript_power_flow_weak_comparison oΩ bΩ ch finE hq hK neK cK a law
  obtain ⟨φ₀,mφ₀,iφ₀,eφ₀,bφ₀,_⟩ := time 1 zero_le_one
  have eq₀ : φ₀ =ᵐ[ℒ] (⇑ξ.val.1) := by simpa only [one_smul] using eφ₀
  have bφ₀' (x : E) : 0 ≤ φ₀ x ∧ ‖φ₀ x‖ ≤ C := by simpa only [one_mul] using bφ₀ x
  refine ⟨S,ξ,φ₀,mφ₀,eq₀,fun x ↦ (bφ₀' x).1,cs,zs,evi,ct,sg,dec,?_,?_⟩
  · intro z
    exact (weak z).trans (integral_congr_ae (eF.mono (fun x e ↦ congrArg (· * z.val.1 x) e)))
  intro ell l0
  let φ (x : E) := ell*φ₀ x
  obtain ⟨mφ,iφ,eφ,bφ,dφ⟩ := scaled_poisson_time_same_representative ξ mφ₀ iφ₀ eq₀ l0 bφ₀'
  refine ⟨φ,fun _ ↦ rfl,mφ,eφ,fun x ↦ (bφ x).1,?_⟩
  intro δ δ0
  let G : E → E := ⇑((ell • ξ).val.2)
  have iG : MemLp G 2 ℒ := Lp.memLp _
  obtain ⟨η,v,f,H,mη,mv,mf,if',iH,law',df,finη,cross⟩ :=
    shift δ δ0 φ (ell*C) (mul_nonneg l0 c0) (fun x _ ↦ (bφ x).1)
      (fun x _ ↦ (bφ x).2) mφ iφ G iG dφ
  have cross' : (dirichletEnergy Ω η).toReal+
      (∫ x in D, inner ℝ ((ell • ξ.val.2) x) (H x)) ≤ (dirichletEnergy Ω κ).toReal := cross
  obtain ⟨u,c,uf,uH,cor,ib⟩ :=
    weak_poisson_lift_energy_inequality oD bΩ ch r0 sub if' iH df F ξ weak cross'
  have cc : AmbientHarmonicCorrection u c := by
    intro z
    have z0 : ∀ᵐ x ∂ℒ, x ∉ D →
        inner ℝ ((ambientCorrectedLift u c).val.2 x) (z.val.2 x) = 0 := by
      apply (ae_restrict_iff' oD.measurableSet.compl).mp
      exact (zeroDirichletGraph_zero_outside oD.measurableSet z).2.mono fun x hx ↦ by
        rw [hx,inner_zero_right]
    change inner ℝ (ambientCorrectedLift u c).val.2 z.val.2 = 0
    rw [L2.inner_def,← setIntegral_eq_integral_of_ae_compl_eq_zero z0]
    exact cor z
  obtain ⟨h,hh,he,_⟩ := ambient_harmonic_correction_classical oD cc
  refine ⟨η,v,f,H,u,c,h,mη,mv,mf,if',iH,law',df,uf,uH,cc,hh,he,finη,?_⟩
  have eq : (∫ x in D, F x*(f x-(ambientCorrectedLift u c).val.1 x)) =
      ∫ x in D, ψ x*(f x-h x) := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self eF,he] with x e e'
    rw [e,e']
  rwa [eq] at ib

#print axioms actual_positive_poisson_shift_comparison
end
end WassersteinHarmonicMapUniqueness
