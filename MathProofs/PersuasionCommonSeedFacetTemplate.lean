import MathProofs.PersuasionFacetDesignMatrix
import MathProofs.PersuasionCommonSeedChords

/-! Turn each nonredundant comparison into an actual finite group of
rational chords with one common seed, well-conditioned crossing fits,
and endpoints locally inside the simplex. -/
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

theorem rational_common_seed_crossings_keep_minor
    (f : (I → ℝ) →L[ℝ] ℝ) (seed : I → ℚ) (points : J → I → ℝ)
    (hseed : ∀ j, f (ratVector seed)<f (points j))
    (U : Set (I → ℝ)) (hU : IsOpen U) (hpoints : ∀ j, points j∈U)
    (minor : (J → I → ℝ) → ℝ) (hc : Continuous minor) (hm : minor points≠0) :
    ∃ q : J → I → ℚ, ∃ s : J → ℝ,
      (∀ j, ratVector (q j)∈U ∧ f (points j)<f (ratVector (q j))) ∧
      (∀ j, s j∈Ioo (0:ℝ) 1 ∧
        f (chord (ratVector seed) (ratVector (q j)) (s j))=f (points j) ∧
        chord (ratVector seed) (ratVector (q j)) (s j)∈U) ∧
      minor (fun j ↦ chord (ratVector seed) (ratVector (q j)) (s j))≠0 := by
  let V := { z | minor z≠0 }
  have hV : IsOpen V := isOpen_ne_fun hc continuous_const
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hV points hm
  have hhalf : 0 < r/2 := by positivity
  have hrec (j : J) : ∃ q : I → ℚ, ∃ s : ℝ,
      (ratVector q∈U ∧ f (points j)<f (ratVector q)) ∧
      (s∈Ioo (0:ℝ) 1 ∧ f (chord (ratVector seed) (ratVector q) s)=f (points j) ∧
        chord (ratVector seed) (ratVector q) s∈U) ∧
      chord (ratVector seed) (ratVector q) s∈ball (points j) (r/2) := by
    obtain ⟨q,hq,hb,_,s,hs,hf,hball⟩ :=
      rational_chord_from_common_seed f seed (points j) (hseed j) U hU (hpoints j) hhalf
    exact ⟨q,s,⟨hq,hb⟩,⟨hs,hf,hball.1⟩,hball.2⟩
  choose q s he hjs hh using hrec
  refine ⟨q,s,he,hjs,hsub ?_⟩
  rw [mem_ball,dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hhalf.le).2 (fun j ↦ ?_)) (by linarith)
  have H := hh j
  rw [mem_ball,dist_eq_norm] at H
  exact H.le

theorem essential_comparison_fixed_rational_chords {d : ℕ} [DecidableEq J]
    (rows : Finset J) (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (j : J) (hj : j∈rows)
    (seed : Fin d → ℚ) (hseed : ratVector seed∈openCoordinateSimplex d)
    (hwin : ∀ k∈rows, 0<f k (ratVector seed))
    (y : Fin d → ℝ) (hy : y∈keepAffineComparisons (coordinateSimplex d) f (rows.erase j))
    (hneg : f j y<0) :
    ∃ pivot : Fin d, ∃ q : Fin d → Fin d → ℚ, ∃ s : Fin d → ℝ,
      (f j).linear (coordinateBasisVector pivot)≠0 ∧
      (∀ i, ratVector (q i)∈openCoordinateSimplex d ∧ f j (ratVector (q i))<0) ∧
      (∀ i, s i∈Ioo (0:ℝ) 1 ∧ f j (chord (ratVector seed) (ratVector (q i)) (s i))=0 ∧
        chord (ratVector seed) (ratVector (q i)) (s i)∈openCoordinateSimplex d ∧
        ∀ k ∈ rows.erase j, 0<f k (chord (ratVector seed) (ratVector (q i)) (s i))) ∧
      (facetDesignMatrix (fun i ↦ chord (ratVector seed) (ratVector (q i)) (s i)) pivot).det≠0 := by
  obtain ⟨t,_,hpin,hpzero,hpother⟩ :=
    essential_row_isolated_crossing rows f j (ratVector seed) y hseed hwin hj hy hneg
  let p := chord (ratVector seed) y t
  have hn : (f j).linear≠0 := by
    intro hh
    have h1 := affine_eq_base_add_linear (f j) (ratVector seed)
    have h2 := affine_eq_base_add_linear (f j) p
    rw [hh,LinearMap.zero_apply,zero_add] at h1 h2
    change f j p=0 at hpzero
    linarith [hwin j hj]
  obtain ⟨pivot,hpiv⟩ := affine_linear_nonzero_coordinate (f j) hn
  obtain ⟨r,hr,hlocal⟩ := facet_patch_strict_neighbors rows f j p hpin hpother
  obtain ⟨z,_,hzspan,hz⟩ := chart_hyperplane_patch_has_d_independent_points (f j) hn hpzero hr
  let g : (Fin d → ℝ) →L[ℝ] ℝ := -(f j).linear.toContinuousLinearMap
  have hseedg (i : Fin d) : g (ratVector seed)<g (z i) := by
    change -(f j).linear (ratVector seed)< -(f j).linear (z i)
    have u := affine_eq_base_add_linear (f j) (ratVector seed)
    have w := affine_eq_base_add_linear (f j) (z i)
    linarith [hwin j hj,(hz i).2]
  have hminor := facet_design_from_spanning_points_nonsingular (f j) pivot hpiv p hpzero z hzspan
  obtain ⟨q,s,hq,hs,hD⟩ := rational_common_seed_crossings_keep_minor g seed z hseedg
    (ball p r) isOpen_ball (fun i ↦ (hz i).1) _ (facet_design_det_continuous pivot) hminor
  refine ⟨pivot,q,s,hpiv,fun i ↦ ⟨(hlocal _ (hq i).1).1,?_⟩,
    fun i ↦ ⟨(hs i).1,?_,(hlocal _ (hs i).2.2).1,(hlocal _ (hs i).2.2).2⟩,hD⟩
  · have he := (hq i).2
    change -(f j).linear (z i) < -(f j).linear (ratVector (q i)) at he
    linarith [affine_eq_base_add_linear (f j) (z i),
      affine_eq_base_add_linear (f j) (ratVector (q i)),(hz i).2]
  · have he := (hs i).2.1
    change -(f j).linear (chord (ratVector seed) (ratVector (q i)) (s i)) =
      -(f j).linear (z i) at he
    linarith [affine_eq_base_add_linear (f j) (z i),
      affine_eq_base_add_linear (f j) (chord (ratVector seed) (ratVector (q i)) (s i)),(hz i).2]

#print axioms rational_common_seed_crossings_keep_minor
#print axioms essential_comparison_fixed_rational_chords

end
end JointPriorBiasPersuasion
