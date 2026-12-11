import MathProofs.PersuasionCommonSeedFacetTemplate
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Finset.Dedup

/-! A literal fixed enumeration of rational cell templates. The proof
chooses a correct finite shape using the true instance, but the controller
only sees finite integers whose decoded rational templates can be tried. -/
namespace JointPriorBiasPersuasion
open Set
noncomputable section

abbrev RationalFacetGroup (d : ℕ) := Fin d × (Fin d → Fin d → ℚ)
abbrev RationalCellTemplate (d : ℕ) := (Fin d → ℚ) × List (RationalFacetGroup d)
abbrev RationalCertificateTemplate (A : Type*) (d : ℕ) := List (A × RationalCellTemplate d)

def decodeCertificateTemplate {A : Type*} [Encodable A] (d n : ℕ) :
    Option (RationalCertificateTemplate A d) :=
  Encodable.decode n

theorem fixed_template_decoded_before_big_horizon {A : Type*} [Encodable A] {d : ℕ}
    (t : RationalCertificateTemplate A d) :
    ∃ n, decodeCertificateTemplate d n=some t ∧ ∀ T>n, n ∈ List.range T := by
  refine ⟨Encodable.encode t,Encodable.encodek t,?_⟩
  intro T hT
  exact List.mem_range.mpr hT

def correctFacetGroup {J : Type*} [DecidableEq J] {d : ℕ}
    (S : Finset J) (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (j : J) (seed : Fin d → ℚ)
    (g : RationalFacetGroup d) : Prop :=
  (f j).linear (coordinateBasisVector g.1)≠0 ∧
  (∀ i, ratVector (g.2 i)∈openCoordinateSimplex d ∧ f j (ratVector (g.2 i))<0) ∧
  ∃ s : Fin d → ℝ,
    (∀ i, s i∈Ioo (0:ℝ) 1 ∧
      f j (chord (ratVector seed) (ratVector (g.2 i)) (s i))=0 ∧
      chord (ratVector seed) (ratVector (g.2 i)) (s i)∈openCoordinateSimplex d ∧
      ∀ k∈S.erase j, 0<f k (chord (ratVector seed) (ratVector (g.2 i)) (s i))) ∧
    (facetDesignMatrix (fun i ↦ chord (ratVector seed) (ratVector (g.2 i)) (s i)) g.1).det≠0

theorem fixed_cell_template_exists {J : Type*} [Fintype J] [DecidableEq J] {d : ℕ}
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (seed : Fin d → ℚ)
    (hseed : ratVector seed∈openCoordinateSimplex d)
    (hwin : ∀ k, 0<f k (ratVector seed)) :
    ∃ S : Finset J, keepAffineComparisons (coordinateSimplex d) f S=
      keepAffineComparisons (coordinateSimplex d) f Finset.univ ∧
    ∃ g : S → RationalFacetGroup d, ∃ t : RationalCellTemplate d,
      t=(seed,S.attach.toList.map (fun j ↦ g j)) ∧
      ∀ j : S, correctFacetGroup S f j.val seed (g j) := by
  classical
  obtain ⟨S,hS,hessential⟩ := essential_comparison_rows (coordinateSimplex d) f
  have H (j : S) : ∃ g : RationalFacetGroup d, correctFacetGroup S f j.val seed g := by
    obtain ⟨y,hy,hneg⟩ := hessential j.val j.prop
    obtain ⟨pivot,q,s,hp,hq,hs,hdet⟩ :=
      essential_comparison_fixed_rational_chords S f j.val j.prop seed hseed (fun k _ ↦ hwin k) y hy hneg
    exact ⟨(pivot,q),hp,hq,s,hs,hdet⟩
  choose g hg using H
  exact ⟨S,hS,g,(seed,S.attach.toList.map fun j ↦ g j),rfl,hg⟩

#print axioms fixed_template_decoded_before_big_horizon
#print axioms fixed_cell_template_exists

end
end JointPriorBiasPersuasion
