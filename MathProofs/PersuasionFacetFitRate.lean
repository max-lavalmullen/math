import MathProofs.PersuasionFacetBisectionAccuracy

/-! Propagate the actual horizon bisection error, through the exact
facet data and the determinant-stable Cramer fit, to the coefficients. -/
namespace JointPriorBiasPersuasion
open Set Matrix Metric
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def observedFacetFitData (points : I → I → ℝ) (pivot : I) : FitData I :=
  (facetDesignMatrix points pivot,fun j ↦ points j pivot)

theorem observedFacetData_nonexpanding (x y : I → I → ℝ) (pivot : I) :
    dist (observedFacetFitData x pivot) (observedFacetFitData y pivot) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def,max_le_iff]
  have h (j k : I) : ‖x j k-y j k‖ ≤ ‖x-y‖ :=
    (norm_le_pi_norm ((x-y) j) k).trans (norm_le_pi_norm (x-y) j)
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x-y))).2
    intro j
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x-y))).2
    intro k
    change ‖(if k=pivot then (1:ℝ) else x j k)-(if k=pivot then 1 else y j k)‖≤_
    by_cases hk : k=pivot
    · simp [hk]
    · simpa [hk] using h j k
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x-y))).2
    intro j
    exact h j pivot

theorem observedFacetFit_stable (z : I → I → ℝ) (pivot : I)
    (hdet : (facetDesignMatrix z pivot).det≠0) :
    ∃ L : NNReal, ∃ R > 0,
      ∀ y : I → I → ℝ, ∀ δ ≥ 0, (∀ j, dist (y j) (z j)≤δ) → δ<R →
        (facetDesignMatrix y pivot).det≠0 ∧
        dist (fitCoefficients (observedFacetFitData y pivot)) (fitCoefficients (observedFacetFitData z pivot))
          ≤ (L:ℝ)*δ := by
  let x := observedFacetFitData z pivot
  obtain ⟨L,R,hR,hgood,hLip⟩ := normalized_fit_lipschitz_near x hdet
  refine ⟨L,R,hR,fun y δ hδ hxy hsmall ↦ ?_⟩
  have hnorm : dist y z ≤ δ := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hδ).2
    intro j
    simpa only [dist_eq_norm] using hxy j
  have hdata := (observedFacetData_nonexpanding y z pivot).trans hnorm
  have hy : observedFacetFitData y pivot∈ball x R := hdata.trans_lt hsmall
  refine ⟨hgood _ hy,?_⟩
  exact (hLip.dist_le_mul _ hy _ (mem_ball_self hR)).trans
    (mul_le_mul_of_nonneg_left hdata L.coe_nonneg)

theorem queried_rational_facet_fit_rate {d : ℕ}
    (label : (Fin d → ℝ) → Bool) (seed : Fin d → ℝ)
    (endpoint : Fin d → Fin d → ℝ)
    (hseed : seed∈coordinateSimplex d) (he : ∀ j, endpoint j ∈ coordinateSimplex d)
    (pivot : Fin d) (s : Fin d → ℝ) (hs : ∀ j, s j∈Ioo (0:ℝ) 1)
    (hy : ∀ j t, t∈Icc (0:ℝ) 1 → t<s j → label (chord seed (endpoint j) t)=true)
    (hn : ∀ j t, t∈Icc (0:ℝ) 1 → s j<t → label (chord seed (endpoint j) t)=false)
    (hdet : (facetDesignMatrix (fun j ↦ chord seed (endpoint j) (s j)) pivot).det≠0) :
    ∃ L : NNReal, ∃ R > 0, ∀ T : ℕ,
      let ε := ((T+1:ℕ):ℝ)⁻¹ ^ (d+3)
      let target := fun j ↦ chord seed (endpoint j) (s j)
      let approximation := fun j ↦
        let out := QueryPlan.eval label (rationalBisection (clipCoordinateChord seed (endpoint j)) 0 1
          (horizonBisectionQueries d T))
        chord seed (endpoint j) (out.1:ℝ)
      ε<R → (facetDesignMatrix approximation pivot).det≠0 ∧
        dist (fitCoefficients (observedFacetFitData approximation pivot))
          (fitCoefficients (observedFacetFitData target pivot)) ≤ (L:ℝ)*ε := by
  obtain ⟨L,R,hr,hStab⟩ :=
    observedFacetFit_stable (fun j ↦ chord seed (endpoint j) (s j)) pivot hdet
  refine ⟨L,R,hr,fun T ↦ ?_⟩
  dsimp only
  intro h
  apply hStab _ _ (by positivity) _ h
  intro j
  exact queried_facet_approximation_error label seed (endpoint j) hseed (he j) (hs j) (hy j) (hn j) T

#print axioms observedFacetData_nonexpanding
#print axioms observedFacetFit_stable
#print axioms queried_rational_facet_fit_rate

end
end JointPriorBiasPersuasion
