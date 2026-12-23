import MathProofs.WassersteinFundamentalPotential
import MathProofs.WassersteinCanonicalLipschitzDirac

/-! The potential of a pole with its classical harmonic boundary
lift removed. This verifies harmonicity off the pole, zero
Dirichlet values, and positive blow-up. Positivity, Δ normalization,
symmetry and CFMS comparison are separate tasks. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem source_pole_ne_boundary {Ω : Set E} (oΩ : IsOpen Ω) (p : Ω) (y : frontier Ω) :
    (y:E) ≠ (p:E) := by
  intro e
  have h : (y:E) ∈ closure Ω \ Ω := by simpa only [frontier,oΩ.interior_eq] using y.property
  exact h.2 (e.symm ▸ p.property)

def fundamentalBoundaryData {Ω : Set E} (oΩ : IsOpen Ω) (p : Ω) : C(frontier Ω,ℝ) :=
  ⟨fun y ↦ sourceFundamentalPotential (p:E) (y:E), continuous_iff_continuousAt.mpr fun y ↦
    (sourceFundamentalPotential_contDiffAt (source_pole_ne_boundary oΩ p y)).continuousAt.comp
      continuous_subtype_val.continuousAt⟩

def canonicalGreenCandidate {Ω : Set E} (oΩ : IsOpen Ω)
    (κ : Kernel Ω (frontier Ω)) (p : Ω) (x : E) : ℝ :=
  sourceFundamentalPotential (p:E) x -
    harmonicBorelExtension κ (⇑(fundamentalBoundaryData oΩ p)) x

set_option maxHeartbeats 1400000 in
theorem canonicalGreenCandidate_dirichlet_properties {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ) (p : Ω) :
    HarmonicOnNhd (canonicalGreenCandidate oΩ κ p) (Ω \ {(p:E)}) ∧
    (∀ (y : frontier Ω) {I : Type*} {l : Filter I} (a : I → Ω),
      Tendsto (fun i ↦ (a i:E)) l (𝓝 (y:E)) →
      Tendsto (fun i ↦ canonicalGreenCandidate oΩ κ p (a i)) l (𝓝 0)) ∧
    (2 ≤ d+1 → Tendsto (canonicalGreenCandidate oΩ κ p) (𝓝[({(p:E)}:Set E)ᶜ] (p:E)) atTop) := by
  let f := fundamentalBoundaryData oΩ p
  let u := harmonicBorelExtension κ (⇑f)
  have G (x : E) : canonicalGreenCandidate oΩ κ p x =
      sourceFundamentalPotential (p:E) x - u x := rfl
  obtain ⟨hu,bdy⟩ := canonical_rigid_classical_continuous_dirichlet oΩ bΩ ch R0 sub κ rep f
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have h := sourceFundamentalPotential_harmonicAt (show x ≠ (p:E) from hx.2)
    have z := h.add ((hu x hx.1).const_smul (c:=(-1:ℝ)))
    simpa [canonicalGreenCandidate,u,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg] using z
  · intro y I l a ha
    have ph := (sourceFundamentalPotential_contDiffAt (source_pole_ne_boundary oΩ p y)).continuousAt.tendsto.comp ha
    have out := ph.sub (bdy y a ha)
    have e : f y = sourceFundamentalPotential (p:E) (y:E) := rfl
    simpa only [Function.comp_def,← G,e,sub_self] using out
  · intro hd
    have pLim := sourceFundamentalPotential_tendsto_at_pole hd (p:E)
    have cu := (hu (p:E) p.property).1.continuousAt.mono_left
      (nhdsWithin_le_nhds (s:=({(p:E)}:Set E)ᶜ))
    have T := pLim.atTop_add cu.neg
    simpa only [Pi.add_apply,sub_eq_add_neg,← G] using T

#print axioms canonicalGreenCandidate_dirichlet_properties
end
end WassersteinHarmonicMapUniqueness
