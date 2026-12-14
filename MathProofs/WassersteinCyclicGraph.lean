import MathProofs.WassersteinCyclicPotential
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A measure carried by a bounded cyclic graph with AC marginals is
carried by a pair of inverse measurable maps, on a strict monotonicity set.
This statement exposes, rather than assumes implicitly, cyclic support. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsAddHaarMeasure m]

def potentialMap (φ : E → ℝ) (x : E) : E :=
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)

theorem potentialMap_measurable (φ : E → ℝ) : Measurable (potentialMap φ) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)

omit [MeasurableSpace E] [BorelSpace E] in
theorem potentialMap_eq {φ : E → ℝ} {x y : E} (h : DifferentiableAt ℝ φ x)
    (s : CouplingSupports φ x y) : potentialMap φ x = y := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  unfold potentialMap
  rw [couplingSupports_fderiv h s]
  change (InnerProductSpace.toDual ℝ E).symm ((InnerProductSpace.toDual ℝ E) y) = y
  exact LinearIsometryEquiv.symm_apply_apply _ _

theorem cyclic_graph_maps {π : Measure (E × E)} {G : Set (E × E)}
    (support : ∀ᵐ p ∂π, p ∈ G)
    (hG : G.Nonempty) (C : ℝ≥0) (bound : ∀ p ∈ G, ‖p.1‖ ≤ C ∧ ‖p.2‖ ≤ C)
    (forward : CyclicMonotoneCouplingSet G)
    (ac₁ : π.map Prod.fst ≪ m) (ac₂ : π.map Prod.snd ≪ m) :
    ∃ (T R : E → E) (B : Set (E × E)),
      Measurable T ∧ Measurable R ∧ MeasurableSet B ∧ B ⊆ G ∧
      (∀ᵐ p ∂π, p ∈ B) ∧
      (∀ p ∈ B, T p.1 = p.2 ∧ R p.2 = p.1) ∧
      (∀ p ∈ B, ∀ q ∈ B, p.1 ≠ q.1 → 0 < ⟪p.1-q.1,p.2-q.2⟫_ℝ) ∧
      (π.map Prod.fst).map T = π.map Prod.snd ∧
      (π.map Prod.snd).map R = π.map Prod.fst ∧
      (π.map Prod.fst).map (fun x ↦ (x,T x)) = π := by
  obtain ⟨φ,Lφ,_,supφ⟩ := cyclic_support_potential forward hG C (fun x h ↦ (bound x h).2)
  obtain ⟨ψ,Lψ,supψ⟩ := cyclic_support_dual_potential hG C (fun p hp ↦ (bound p hp).1) supφ
  have dx : ∀ᵐ p ∂π, DifferentiableAt ℝ φ p.1 :=
    ae_of_ae_map (p:=fun x ↦ DifferentiableAt ℝ φ x) measurable_fst.aemeasurable
      (ac₁.ae_le (Lφ.ae_differentiableAt (μ:=m)))
  have dy : ∀ᵐ p ∂π, DifferentiableAt ℝ ψ p.2 :=
    ae_of_ae_map (p:=fun y ↦ DifferentiableAt ℝ ψ y) measurable_snd.aemeasurable
      (ac₂.ae_le (Lψ.ae_differentiableAt (μ:=m)))
  let good (p : E × E) := p ∈ G ∧ DifferentiableAt ℝ φ p.1 ∧ DifferentiableAt ℝ ψ p.2
  have aeG : ∀ᵐ p ∂π, good p := support.and (dx.and dy)
  obtain ⟨N,hN,mN,zN⟩ := exists_measurable_superset_of_null (ae_iff.mp aeG)
  let B := Nᶜ
  have inB : ∀ᵐ p ∂π, p ∈ B := by
    simpa only [ae_iff,B,mem_compl_iff,not_not,setOf_mem_eq] using zN
  have sub {p} (hp : p ∈ B) : good p := by
    by_contra h
    exact hp (hN h)
  have mp (p) (hp : p ∈ B) :
      potentialMap φ p.1 = p.2 ∧ potentialMap ψ p.2 = p.1 := by
    obtain ⟨g,d,e⟩ := sub hp
    exact ⟨potentialMap_eq d (supφ p g),
      potentialMap_eq e (supψ p g)⟩
  have mT := potentialMap_measurable φ
  have mR := potentialMap_measurable ψ
  refine ⟨potentialMap φ,potentialMap ψ,B,mT,mR,mN.compl,fun p hp ↦ (sub hp).1,inB,mp,?_,?_,?_,?_⟩
  · intro p hp q hq neq
    obtain ⟨gp,dp,ep⟩ := sub hp
    have gq := (sub hq).1
    exact couplingSupports_strict dp ep (supφ p gp) (supφ q gq)
      (supψ p gp)
      (supψ q gq) neq
  · rw [Measure.map_map mT measurable_fst]
    apply Measure.map_congr
    filter_upwards [inB] with p hp using (mp p hp).1
  · rw [Measure.map_map mR measurable_snd]
    apply Measure.map_congr
    filter_upwards [inB] with p hp using (mp p hp).2
  · have h : Measurable (fun x ↦ (x,potentialMap φ x)) := measurable_id.prodMk mT
    rw [Measure.map_map h measurable_fst]
    calc
      _ = π.map id := ?_
      _ = π := Measure.map_id
    apply Measure.map_congr
    filter_upwards [inB] with p hp
    exact Prod.ext rfl (mp p hp).1

#print axioms potentialMap_measurable
#print axioms potentialMap_eq
#print axioms cyclic_graph_maps
end
end WassersteinHarmonicMapUniqueness
