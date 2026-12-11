import MathProofs.PersuasionSimplexChart
import MathProofs.PersuasionRationalFacetCrossing
import Mathlib.Analysis.Normed.Affine.Isometry

/-! An irredundant finite halfspace description inside the simplex. Each
retained comparison has an exposed local facet patch strictly away from
the simplex boundary and every other retained comparison. -/
namespace JointPriorBiasPersuasion
open Set Metric
open scoped BigOperators
noncomputable section

variable {J E : Type*} [AddCommGroup E] [Module ℝ E]

def keepAffineComparisons (D : Set E) (f : J → E →ᵃ[ℝ] ℝ) (rows : Finset J) : Set E :=
  {x ∈ D | ∀ j ∈ rows, 0 ≤ f j x}

theorem essential_comparison_rows [Fintype J] [DecidableEq J]
    (D : Set E) (f : J → E →ᵃ[ℝ] ℝ) :
    ∃ rows : Finset J, keepAffineComparisons D f rows=keepAffineComparisons D f Finset.univ ∧
      ∀ j ∈ rows, ∃ y ∈ keepAffineComparisons D f (rows.erase j), f j y < 0 := by
  classical
  let candidates : Finset (Finset J) := Finset.univ.powerset.filter
    (fun S ↦ keepAffineComparisons D f S=keepAffineComparisons D f Finset.univ)
  have hn : candidates.Nonempty :=
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),rfl⟩⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image candidates Finset.card hn
  have he := (Finset.mem_filter.mp hS).2
  refine ⟨S,he,fun j hj ↦ ?_⟩
  by_contra! h
  have hEq : keepAffineComparisons D f (S.erase j)=keepAffineComparisons D f S := by
    apply Subset.antisymm
    · intro y hy
      refine ⟨hy.1,fun k hk ↦ ?_⟩
      by_cases hkj : k=j
      · simpa only [hkj] using h y hy
      · exact hy.2 k (Finset.mem_erase.mpr ⟨hkj,hk⟩)
    · intro y hy
      exact ⟨hy.1,fun k hk ↦ hy.2 k (Finset.mem_of_mem_erase hk)⟩
  have hm : S.erase j ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hEq.trans he⟩
  exact (not_lt_of_ge (hmin _ hm)) (Finset.card_erase_lt_of_mem hj)

theorem affine_eq_base_add_linear (a : E →ᵃ[ℝ] ℝ) (x : E) :
    a x=a.linear x+a 0 := by
  have h := a.map_vadd' 0 x
  change a (x+0)=a.linear x+a 0 at h
  simpa using h

theorem affine_interpolation (a : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    a ((1-t) • x+t • y)=(1-t)*a x+t*a y := by
  rw [affine_eq_base_add_linear a ((1-t) • x+t • y),
    affine_eq_base_add_linear a x,affine_eq_base_add_linear a y]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem chart_interpolation_strict {d : ℕ} (x y : Fin d → ℝ) (t : ℝ)
    (hx : x ∈ openCoordinateSimplex d) (hy : y ∈ coordinateSimplex d)
    (ht : t ∈ Ioo (0:ℝ) 1) : chord x y t ∈ openCoordinateSimplex d := by
  refine ⟨fun i ↦ ?_,?_⟩
  · change 0 < (1-t)*x i+t*y i
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (hx.1 i))
      (mul_nonneg ht.1.le (hy.1 i))
  · change (∑ i : Fin d, ((1-t)*x i+t*y i))<1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have A := mul_lt_mul_of_pos_left hx.2 (sub_pos.mpr ht.2)
    have B := mul_le_mul_of_nonneg_left hy.2 ht.1.le
    nlinarith only [A,B]

theorem essential_row_isolated_crossing {d : ℕ} [DecidableEq J] (rows : Finset J)
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (j : J)
    (seed endpoint : Fin d → ℝ)
    (hseed : seed ∈ openCoordinateSimplex d) (hwin : ∀ k ∈ rows, 0 < f k seed)
    (hj : j∈rows) (he : endpoint ∈ keepAffineComparisons (coordinateSimplex d) f (rows.erase j))
    (hneg : f j endpoint<0) :
    ∃ t ∈ Ioo (0:ℝ) 1, (chord seed endpoint t) ∈ openCoordinateSimplex d ∧
      f j (chord seed endpoint t)=0 ∧
      ∀ k ∈ rows.erase j, 0 < f k (chord seed endpoint t) := by
  let a := f j seed
  let b := f j endpoint
  have ha : 0 < a := hwin j hj
  have hb : b < 0 := hneg
  have hab : 0 < a-b := by linarith
  let t := a/(a-b)
  have ht : t ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos ha hab,(div_lt_one hab).2 (by linarith)⟩
  refine ⟨t,ht,chart_interpolation_strict seed endpoint t hseed he.1 ht,?_,?_⟩
  · rw [chord,affine_interpolation]
    change (1-a/(a-b))*a+(a/(a-b))*b=0
    field_simp [hab.ne'] <;> ring
  · intro k hk
    rw [chord,affine_interpolation]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr ht.2) (hwin k (Finset.mem_of_mem_erase hk)))
      (mul_nonneg ht.1.le (he.2 k hk))

theorem facet_patch_strict_neighbors {d : ℕ} [DecidableEq J] (rows : Finset J)
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (j : J) (p : Fin d → ℝ)
    (hp : p ∈ openCoordinateSimplex d) (hf : ∀ k ∈ rows.erase j, 0 < f k p) :
    ∃ r > 0, ∀ x ∈ ball p r, x ∈ openCoordinateSimplex d ∧
      ∀ k ∈ rows.erase j, 0 < f k x := by
  let U : Set (Fin d → ℝ) := openCoordinateSimplex d ∩
    (⋂ k ∈ rows.erase j, {x | 0 < f k x})
  have hU : IsOpen U := by
    apply (openCoordinateSimplex_isOpen d).inter
    apply isOpen_biInter_finset
    intro k _
    apply isOpen_lt continuous_const
    exact (AffineMap.continuous_linear_iff).mp (f k).linear.continuous_of_finiteDimensional
  have hm : p ∈ U := ⟨hp,by simpa using hf⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU p hm
  refine ⟨r,hr,fun x hx ↦ ⟨(hs hx).1,?_⟩⟩
  simpa using (hs hx).2

#print axioms essential_comparison_rows
#print axioms essential_row_isolated_crossing
#print axioms facet_patch_strict_neighbors

end
end JointPriorBiasPersuasion
