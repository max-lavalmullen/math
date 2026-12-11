import MathProofs.PersuasionGridVolumeCertificate
import MathProofs.PersuasionHorizonCertificate
import Mathlib.Algebra.Order.Floor.Semiring

/-! A literal rational mesh of the unit box in likelihood coordinates.
Its cubes cover the entire unit box, are a.e. disjoint, and each has
exactly (n+1)^(-d) Haar unit-volume. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory Matrix
open scoped BigOperators ENNReal
noncomputable section

abbrev CubeGridIndex (d n : ℕ) := Fin d → Fin (n+1)

def gridLower {d n : ℕ} (k : CubeGridIndex d n) (i : Fin d) : ℝ :=
  ((k i).val:ℝ)/((n+1:ℕ):ℝ)

def gridUpper {d n : ℕ} (k : CubeGridIndex d n) (i : Fin d) : ℝ :=
  (((k i).val+1:ℕ):ℝ)/((n+1:ℕ):ℝ)

def closedGridCube {d n : ℕ} (k : CubeGridIndex d n) : Set (Fin d → ℝ) :=
  Icc (gridLower k) (gridUpper k)

theorem gridUpper_minus_lower {d n : ℕ} (k : CubeGridIndex d n) (i : Fin d) :
    gridUpper k i-gridLower k i=horizonRatio n := by
  unfold gridUpper gridLower horizonRatio
  push_cast
  ring

theorem cube_grid_covers (d n : ℕ) :
    (Icc (0:Fin d → ℝ) 1)=⋃ k:CubeGridIndex d n, closedGridCube k := by
  ext x
  change (∀ i,0≤x i) ∧ (∀ i,x i≤1) ↔ x∈⋃ k:CubeGridIndex d n, closedGridCube k
  rw [mem_iUnion]
  constructor
  · rintro ⟨hx₀,hx₁⟩
    let N : ℝ := ((n+1:ℕ):ℝ)
    have hN : 0<N := by dsimp [N]; positivity
    let idx (i : Fin d) : Fin (n+1) :=
      ⟨min n ⌊N*x i⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
    refine ⟨idx,⟨fun i ↦ ?_,fun i ↦ ?_⟩⟩
    · change ((min n ⌊N*x i⌋₊ : ℕ):ℝ)/N≤x i
      apply (div_le_iff₀ hN).2
      calc
        _ ≤ N*x i := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hN.le (hx₀ i)))
        _ = x i*N := mul_comm _ _
    · change x i≤(((min n ⌊N*x i⌋₊+1:ℕ):ℝ)/N)
      apply (le_div_iff₀ hN).2
      calc
        x i*N=N*x i := mul_comm _ _
        _ ≤ _ := by
          by_cases hh : ⌊N*x i⌋₊≤n
          · rw [min_eq_right hh,Nat.cast_add,Nat.cast_one]
            exact (Nat.lt_floor_add_one (N*x i)).le
          · rw [min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hh))]
            exact (mul_le_mul_of_nonneg_left (hx₁ i) hN.le).trans (by simp [N])
  · rintro ⟨k,hk⟩
    refine ⟨fun i ↦ ?_,fun i ↦ (hk.2 i).trans ?_⟩
    · exact (show 0≤gridLower k i by unfold gridLower; positivity).trans (hk.1 i)
    · unfold gridUpper
      exact (div_le_one (by positivity)).2 (Nat.cast_le.mpr (Nat.succ_le_of_lt (k i).isLt))

theorem grid_rep_coordinate_error {d n : ℕ} (k : CubeGridIndex d n) {x : Fin d → ℝ}
    (hx : x∈closedGridCube k) :
    ‖x-gridLower k‖≤horizonRatio n := by
  apply (pi_norm_le_iff_of_nonneg (horizonRatio_positive n).le).2
  intro i
  change ‖x i-gridLower k i‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hx.1 i)),← gridUpper_minus_lower k i]
  exact sub_le_sub_right (hx.2 i) _

theorem grid_cube_volume {d n : ℕ} (k : CubeGridIndex d n) :
    volume (closedGridCube k)=ENNReal.ofReal (horizonRatio n^d) := by
  rw [closedGridCube,Real.volume_Icc_pi]
  simp only [gridUpper_minus_lower,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [ENNReal.ofReal_pow (horizonRatio_positive n).le]

private theorem ordered_cube_inter_subset_plane {d n : ℕ} (a b : CubeGridIndex d n)
    (i : Fin d) (h : (a i).val<(b i).val) :
    closedGridCube a ∩ closedGridCube b ⊆ {x | x i=gridUpper a i} := by
  intro x hx
  apply le_antisymm (hx.1.2 i)
  refine le_trans ?_ (hx.2.1 i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Nat.succ_le_of_lt h)

theorem grid_cubes_pairwise_aeDisjoint (d n : ℕ) :
    Pairwise (fun a b : CubeGridIndex d n ↦ AEDisjoint volume (closedGridCube a) (closedGridCube b)) := by
  intro a b hab
  have hi : ∃ i, a i≠b i := by
    by_contra! H
    exact hab (funext H)
  obtain ⟨i,hi⟩ := hi
  have hval : (a i).val≠(b i).val := fun h ↦ hi (Fin.ext h)
  have H (c : ℝ) : volume {x : Fin d → ℝ | x i=c}=0 := by
    let f : (Fin d → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ).toAffineMap
    let g : (Fin d → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ c
    have h := null_distinct_affine_tie (volume : Measure (Fin d → ℝ)) f g
      ⟨fun _ ↦ c+1,by change c+1≠c; linarith⟩
    exact h
  rcases lt_or_gt_of_ne hval with h|h
  · apply measure_mono_null _ (H (gridUpper a i))
    exact ordered_cube_inter_subset_plane a b i h
  · apply measure_mono_null _ (H (gridUpper b i))
    rw [inter_comm]
    exact ordered_cube_inter_subset_plane b a i h

#print axioms cube_grid_covers
#print axioms grid_rep_coordinate_error
#print axioms grid_cube_volume
#print axioms grid_cubes_pairwise_aeDisjoint

end
end JointPriorBiasPersuasion
