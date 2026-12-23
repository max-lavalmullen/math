import MathProofs.PersuasionRationalCubeGrid
import MathProofs.PersuasionChartVertexCertificate
import Mathlib.Analysis.SpecificLimits.Basic

/-! The grid bounds are finite rational computations on the fitted
polytope's input rows. The real volume lies in the bracket and arbitrarily
small rational gaps are reached after finitely many refinements. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory Matrix Filter
open scoped BigOperators Topology ENNReal Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {d : ℕ}

def rationalRowErrorScale (A : Matrix J (Fin d) ℚ) : ℚ :=
  1+∑ j,∑ i, |A j i|

def rationalGridCenter {n : ℕ} (k : CubeGridIndex d n) (i : Fin d) : ℚ :=
  ((k i).val:ℚ)/((n+1:ℕ):ℚ)

def rationalGridMargin (A : Matrix J (Fin d) ℚ) (b : J → ℚ) {n : ℕ}
    (k : CubeGridIndex d n) (j : J) : ℚ :=
  b j-∑ i,A j i*rationalGridCenter k i

def testRationalGridInner (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (n : ℕ) :
    Finset (CubeGridIndex d n) :=
  Finset.univ.filter fun k ↦ ∀ j, rationalRowErrorScale A / ((n+1:ℕ):ℚ) ≤ rationalGridMargin A b k j

def testRationalGridOuter (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (n : ℕ) :
    Finset (CubeGridIndex d n) :=
  Finset.univ.filter fun k ↦ ∀ j, -(rationalRowErrorScale A / ((n+1:ℕ):ℚ)) ≤ rationalGridMargin A b k j

def rationalVolumeLower (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (n : ℕ) : ℚ :=
  ((testRationalGridInner A b n).card:ℚ)*(1/((n+1:ℕ):ℚ))^d

def rationalVolumeUpper (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (n : ℕ) : ℚ :=
  ((testRationalGridOuter A b n).card:ℚ)*(1/((n+1:ℕ):ℚ))^d

noncomputable section

def rationalPolytopeSlack (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (j : J) :
    (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (b j:ℝ)-(rationalRowsReal A j).toAffineMap

theorem rationalPolytopeSlack_apply (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (j : J) (x : Fin d → ℝ) :
    rationalPolytopeSlack A b j x=(b j:ℝ)-∑ i,(A j i:ℝ)*x i := by
  rfl

theorem rationalSlack_grid_applies (A : Matrix J (Fin d) ℚ) (b : J → ℚ) {n : ℕ}
    (k : CubeGridIndex d n) (j : J) :
    rationalPolytopeSlack A b j (gridLower k)=(rationalGridMargin A b k j:ℝ) := by
  rw [rationalPolytopeSlack_apply]
  push_cast [rationalGridMargin,rationalGridCenter,gridLower] <;> rfl

theorem rationalRowErrorScale_real_pos (A : Matrix J (Fin d) ℚ) :
    0<(rationalRowErrorScale A:ℝ) := by
  unfold rationalRowErrorScale
  push_cast
  positivity

theorem rationalSlack_in_cube_error (A : Matrix J (Fin d) ℚ) (b : J → ℚ) {n : ℕ}
    (k : CubeGridIndex d n) {x : Fin d → ℝ} (hx : x∈closedGridCube k) (j : J) :
    |rationalPolytopeSlack A b j x-rationalPolytopeSlack A b j (gridLower k)|≤
      (rationalRowErrorScale A:ℝ)*horizonRatio n := by
  have h := grid_rep_coordinate_error k hx
  have hsum : |∑ i,(A j i:ℝ)*(gridLower k i-x i)|≤
      (∑ i,|(A j i:ℝ)|)*horizonRatio n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_sub_comm,← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x-gridLower k) i).trans h
  simp only [rationalPolytopeSlack_apply]
  rw [show ((b j:ℝ)-∑ i,(A j i:ℝ)*x i)-((b j:ℝ)-∑ i,(A j i:ℝ)*gridLower k i)=
      ∑ i,(A j i:ℝ)*(gridLower k i-x i) by simp only [mul_sub,Finset.sum_sub_distrib]; ring]
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (horizonRatio_positive n).le)
  unfold rationalRowErrorScale
  push_cast
  have H : (∑ i,|(A j i:ℝ)|)≤∑ k,∑ i,|(A k i:ℝ)| :=
    Finset.single_le_sum (f:=fun k : J ↦ ∑ i : Fin d,|(A k i:ℝ)|)
      (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
  linarith

theorem rational_grid_tests_exact (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (n : ℕ) :
    testRationalGridInner A b n=gridInnerLabelSet (rationalPolytopeSlack A b) gridLower
      ((rationalRowErrorScale A:ℝ)*horizonRatio n) ∧
    testRationalGridOuter A b n=gridOuterLabelSet (rationalPolytopeSlack A b) gridLower
      ((rationalRowErrorScale A:ℝ)*horizonRatio n) := by
  have H : ((rationalRowErrorScale A / ((n+1:ℕ):ℚ):ℚ):ℝ) =
      (rationalRowErrorScale A:ℝ)*horizonRatio n := by
    unfold horizonRatio
    push_cast
    ring
  constructor
  · ext k
    simp only [testRationalGridInner,gridInnerLabelSet,Finset.mem_filter,Finset.mem_univ,true_and,
      rationalSlack_grid_applies,← H,Rat.cast_le]
  · ext k
    simp only [testRationalGridOuter,gridOuterLabelSet,Finset.mem_filter,Finset.mem_univ,true_and,
      rationalSlack_grid_applies,← H,← Rat.cast_neg,Rat.cast_le]

theorem gridUnion_real_volume {n : ℕ} (S : Finset (CubeGridIndex d n)) :
    volume.real (gridUnion closedGridCube S)=(S.card:ℝ)*horizonRatio n^d := by
  rw [Measure.real,grid_union_exact_measure volume (@closedGridCube d n) S
    (fun k ↦ isClosed_Icc.measurableSet) (grid_cubes_pairwise_aeDisjoint d n)]
  simp only [grid_cube_volume,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg (horizonRatio_positive n).le d)]

theorem rational_box_volume_bounds (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (n : ℕ) :
    let C := affineMarginSlice (Icc (0:Fin d→ℝ) 1) (rationalPolytopeSlack A b) 0
    (rationalVolumeLower A b n:ℝ)≤volume.real C ∧ volume.real C≤(rationalVolumeUpper A b n:ℝ) := by
  let D := Icc (0:Fin d→ℝ) 1
  let E := (rationalRowErrorScale A:ℝ)*horizonRatio n
  have hD : volume D≠∞ := isCompact_Icc.measure_lt_top.ne
  rcases grid_margin_volume_bracket D (rationalPolytopeSlack A b) closedGridCube gridLower
    (cube_grid_covers d n) E (mul_nonneg (rationalRowErrorScale_real_pos A).le (horizonRatio_positive n).le)
    (fun k x hx j ↦ rationalSlack_in_cube_error A b k hx j) with ⟨_,hI,hO,hU⟩
  have hC : volume (affineMarginSlice D (rationalPolytopeSlack A b) 0)≠∞ :=
    ne_of_lt ((measure_mono (fun _ hx ↦ hx.1 : affineMarginSlice D (rationalPolytopeSlack A b) 0⊆D)).trans_lt
      (lt_top_iff_ne_top.mpr hD))
  have hOuter : volume (gridUnion closedGridCube (gridOuterLabelSet (rationalPolytopeSlack A b) gridLower E))≠∞ :=
    ne_of_lt ((measure_mono (hU.trans (fun _ hx ↦ hx.1))).trans_lt (lt_top_iff_ne_top.mpr hD))
  obtain ⟨hIn,hOut⟩ := rational_grid_tests_exact A b n
  have L := measureReal_mono hI hC (μ:=volume)
  have U := measureReal_mono hO hOuter (μ:=volume)
  rw [← hIn,gridUnion_real_volume] at L
  rw [← hOut,gridUnion_real_volume] at U
  unfold rationalVolumeLower rationalVolumeUpper
  push_cast
  simpa [horizonRatio,one_div,D] using And.intro L U

theorem rational_volume_gap_reaches_any_positive_tolerance
    (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (hn : ∀ j, ∃ x, rationalPolytopeSlack A b j x≠0) (ε : ℚ) (hε : 0<ε) :
    ∃ n : ℕ, rationalVolumeUpper A b n-rationalVolumeLower A b n<ε := by
  let D := Icc (0:Fin d→ℝ) 1
  let err := fun n ↦ (rationalRowErrorScale A:ℝ)*horizonRatio n
  have hE : 0<(rationalRowErrorScale A:ℝ) := rationalRowErrorScale_real_pos A
  have hmono : Antitone err := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ hE.le
    unfold horizonRatio
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by exact_mod_cast Nat.add_le_add_right hij 1)
  have he : ∀ n, 0<err n := fun n ↦ mul_pos hE (horizonRatio_positive n)
  have hv : Tendsto horizonRatio atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim : Tendsto err atTop (𝓝 0) := by
    have HH : Tendsto (fun _ : ℕ ↦ (rationalRowErrorScale A:ℝ)) atTop
        (𝓝 (rationalRowErrorScale A:ℝ)) := tendsto_const_nhds
    simpa only [mul_zero] using HH.mul hv
  have ht : (0:ℝ)<(ε:ℝ) := by exact_mod_cast hε
  obtain ⟨n,h⟩ := (successive_grid_enclosures_converge_in_width volume D isClosed_Icc.measurableSet
    (isCompact_Icc.measure_lt_top.ne) (rationalPolytopeSlack A b) hn
    (fun _ ↦ closedGridCube) (fun _ ↦ gridLower) err (fun n ↦ cube_grid_covers d n)
    he hmono hlim (fun _ k x hx j ↦ rationalSlack_in_cube_error A b k hx j) (ε:ℝ) ht).exists
  obtain ⟨hIn,hOut⟩ := rational_grid_tests_exact A b n
  change volume.real (gridUnion closedGridCube (gridOuterLabelSet (rationalPolytopeSlack A b) gridLower (err n)))-
    volume.real (gridUnion closedGridCube (gridInnerLabelSet (rationalPolytopeSlack A b) gridLower (err n)))<(ε:ℝ) at h
  dsimp only [err] at h
  rw [← hIn,← hOut,gridUnion_real_volume,gridUnion_real_volume] at h
  refine ⟨n,?_⟩
  have HH : (rationalVolumeUpper A b n:ℝ)-(rationalVolumeLower A b n:ℝ)<(ε:ℝ) := by
    push_cast [rationalVolumeLower,rationalVolumeUpper]
    simpa [horizonRatio,one_div] using h
  exact_mod_cast HH

#print axioms gridUnion_real_volume
#print axioms rational_box_volume_bounds
#print axioms rational_volume_gap_reaches_any_positive_tolerance

end
end JointPriorBiasPersuasion
