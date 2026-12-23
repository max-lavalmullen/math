import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Soundness of the volume accounting in the likelihood-cell certificate:
pairwise intersections are null affine hyperplanes, so a small total lost
volume bounds the missing volume of every single cell. -/
namespace JointPriorBiasPersuasion
open MeasureTheory Set
open scoped ENNReal
noncomputable section

section Tie
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem null_distinct_affine_tie (μ : Measure E) [μ.IsAddHaarMeasure]
    (f g : E →ᵃ[ℝ] ℝ) (hne : ∃ x, f x ≠ g x) :
    μ {x | f x = g x} = 0 := by
  let Z : AffineSubspace ℝ E := (affineSpan ℝ ({0} : Set ℝ)).comap (f-g)
  have hz : (↑Z : Set E) = {x | f x=g x} := by
    ext x
    change x ∈ Z ↔ f x = g x
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
    change f x - g x = 0 ↔ f x = g x
    exact sub_eq_zero
  have hZ : Z ≠ ⊤ := by
    intro he
    obtain ⟨x,hx⟩ := hne
    apply hx
    have H : x ∈ (↑Z : Set E) := by simp [he]
    rw [hz] at H
    exact H
  rw [← hz]
  exact μ.addHaar_affineSubspace Z hZ

def weakAffineCell {A : Type*} (X : Set E) (U : A → E →ᵃ[ℝ] ℝ) (a : A) : Set E :=
  {x ∈ X | ∀ j, U j x ≤ U a x}

theorem affine_cells_pairwise_ae_disjoint {A : Type*} (μ : Measure E) [μ.IsAddHaarMeasure]
    (X : Set E) (U : A → E →ᵃ[ℝ] ℝ) (S : Finset A)
    (hseed : ∀ i ∈ S, ∃ x, ∀ j ∈ S, i ≠ j → U j x < U i x) :
    Set.Pairwise (↑S : Set A) (fun i j => AEDisjoint μ (weakAffineCell X U i) (weakAffineCell X U j)) := by
  intro i hi j hj hne
  obtain ⟨x,hx⟩ := hseed i hi
  have hTie := null_distinct_affine_tie μ (U i) (U j) ⟨x,(hx j hj hne).ne'⟩
  apply measure_mono_null _ hTie
  intro y hy
  exact le_antisymm (hy.2.2 i) (hy.1.2 j)

end Tie

theorem cell_volume_certificate_sound {E A : Type*} [MeasurableSpace E]
    (μ : Measure E) (X : Set E) (S : Finset A) (C Q : A → Set E) (ε : ℝ≥0∞)
    (hX : μ X ≠ ∞) (hcover : X = ⋃ a ∈ S, C a)
    (hdisj : Set.Pairwise (↑S : Set A) (fun i j => AEDisjoint μ (C i) (C j)))
    (hC : ∀ a ∈ S, MeasurableSet (C a)) (hQ : ∀ a ∈ S, MeasurableSet (Q a))
    (hsub : ∀ a ∈ S, Q a ⊆ C a)
    (hcert : μ X ≤ (∑ a ∈ S, μ (Q a)) + ε) :
    ∀ a ∈ S, μ (C a \ Q a) ≤ ε := by
  have htotal : μ X = ∑ a ∈ S, μ (C a) := by
    rw [hcover, measure_biUnion_finset₀ hdisj (fun a ha => (hC a ha).nullMeasurableSet)]
  have hpart (a : A) (ha : a ∈ S) : μ (C a) = μ (C a \ Q a) + μ (Q a) := by
    have H := measure_diff_add_inter (μ := μ) (C a) (hQ a ha)
    rw [inter_eq_right.mpr (hsub a ha)] at H
    exact H.symm
  have he : μ X = (∑ a ∈ S, μ (Q a)) + ∑ a ∈ S, μ (C a \ Q a) := by
    rw [htotal,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a ha => (hpart a ha).trans (add_comm ..))
  have hfin : (∑ a ∈ S, μ (Q a)) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hX)
    rw [he]
    exact le_add_right le_rfl
  have hε : (∑ a ∈ S, μ (C a \ Q a)) ≤ ε := by
    apply ENNReal.le_of_add_le_add_left hfin
    rwa [← he]
  intro a ha
  exact (Finset.single_le_sum (fun j _ => (zero_le (μ (C j \ Q j)))) ha).trans hε

#print axioms affine_cells_pairwise_ae_disjoint
#print axioms cell_volume_certificate_sound
end
end JointPriorBiasPersuasion
