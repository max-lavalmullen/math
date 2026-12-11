import MathProofs.PersuasionTrialQueryTrees
import MathProofs.PersuasionHorizonCertificate

/-! For a fixed correct rational chord group, the actual returned
query labels, computed Cramer fit and normalized rational rows
converge uniformly to the scaled true comparison at the stated rate. -/
namespace JointPriorBiasPersuasion
open Set Filter Matrix Metric
open scoped Topology
noncomputable section

theorem eventually_cast_horizon_gt (x : ℝ) : ∀ᶠ T : ℕ in atTop, x<((T+1:ℕ):ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  refine (eventually_ge_atTop n).mono fun T hT ↦ hn.trans_le ?_
  exact_mod_cast (show n≤T+1 by omega)

theorem eventually_horizonPow_lt (k : ℕ) (R : ℝ) (hR : 0<R) :
    ∀ᶠ T : ℕ in atTop, horizonRatio T^(k+1)<R := by
  filter_upwards [eventually_cast_horizon_gt R⁻¹] with T hT
  have h : horizonRatio T < R := by
    rw [horizonRatio,inv_lt_comm₀ (by positivity) hR]
    exact hT
  rw [pow_succ]
  exact (mul_le_of_le_one_left (horizonRatio_positive T).le
    (pow_le_one₀ (horizonRatio_positive T).le (horizonRatio_le_one T))).trans_lt h

variable {d : ℕ} {A J : Type*} [DecidableEq A] [Fintype J] [DecidableEq J]

def labelFor (respond : (Fin d → ℝ) → A) (a : A) : (Fin d → ℝ) → Bool :=
  fun q ↦ decide (respond q=a)

theorem goodRationalFacetGroup_rate
    (respond : (Fin d → ℝ) → A) (a : A)
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (rows : Finset J) (j : J) (hj : j∈rows)
    (hrows : keepAffineComparisons (coordinateSimplex d) f rows=
      keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (hsound : ∀ x∈coordinateSimplex d, respond x=a →
      x∈keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (hstrict : ∀ x∈coordinateSimplex d, (∀ k, 0<f k x) → respond x=a)
    (seed : Fin d → ℚ) (hseed : rationalOpenChart seed) (hwin : ∀ k, 0<f k (ratVector seed))
    (g : RationalFacetGroup d) (hg : correctFacetGroup rows f j seed g) :
    ∃ c>0, ∃ C≥0, ∀ᶠ T : ℕ in atTop,
      let pts := QueryPlan.eval (fun q ↦ respond (ratVector q)) (observedRationalFacet a seed g T)
      let coef := rationalFacetCoefficients pts g.1
      let r := rationalNormalizedFacet coef g.1 seed
      (rationalFacetDesign pts g.1).det≠0 ∧
        ∀ x∈coordinateSimplex d,
        |((r.2:ℝ)-(∑ i,(r.1 i:ℝ)*x i))-c*f j x|≤C*horizonRatio T^(d+3) := by
  obtain ⟨hp,he,s,hs,hdet⟩ := hg
  let q := ratVector seed
  let e := fun i ↦ ratVector (g.2 i)
  let w := trueFacetGraphCoefficients (f j) g.1
  have hqD : q∈coordinateSimplex d := openChart_subset_closed d ((rationalOpenChart_iff _).1 hseed)
  have heD (i : Fin d) : e i∈coordinateSimplex d := openChart_subset_closed d (he i).1
  have hcuts (i : Fin d) := true_label_cut_at_retained_facet f rows j hj hrows (labelFor respond a)
    (fun x hx ha ↦ hsound x hx (of_decide_eq_true ha))
    (fun x hx ha ↦ decide_eq_true (hstrict x hx ha))
    q (e i) hqD (heD i) hwin (he i).2 (s i) (hs i).1 (hs i).2.1 (hs i).2.2.2
  obtain ⟨L,R,hR,hfit⟩ := queried_rational_facet_fit_rate (labelFor respond a) q e hqD heD g.1 s
    (fun i ↦ (hs i).1) (fun i ↦ (hcuts i).1) (fun i ↦ (hcuts i).2) hdet
  have htrue : fitCoefficients
      (observedFacetFitData (fun i ↦ chord q (e i) (s i)) g.1)=w :=
    facet_fit_of_true_crossings _ _ hp _ (fun i ↦ (hs i).2.1) hdet
  have hpositive : 0 < |facetResidual w g.1 q| := by
    apply abs_pos.mpr
    intro hz
    have h := true_facet_graph_residual (f j) g.1 hp q
    change (f j).linear (coordinateBasisVector g.1)*facetResidual w g.1 q=f j q at h
    rw [hz,mul_zero] at h
    linarith [hwin j]
  let r₀ := min R (|facetResidual w g.1 q|/(2*(L:ℝ)+1))
  have hr₀ : 0<r₀ := lt_min hR (div_pos hpositive (by positivity))
  obtain ⟨c,hc,hcEq⟩ := orientedNormalizedFacet_true_positive_multiple (f j) g.1 hp q (hwin j)
  refine ⟨c,hc,(3+2*‖w‖)*(L:ℝ),by positivity,?_⟩
  filter_upwards [eventually_horizonPow_lt (d+2) r₀ hr₀] with T hT
  have hr₀R : r₀≤R := min_le_left _ _
  let ε := horizonRatio T^(d+3)
  have hepsR : ε<R := hT.trans_le hr₀R
  obtain ⟨hdevDet,hdevClose⟩ := hfit T hepsR
  let pts := QueryPlan.eval (fun q ↦ respond (ratVector q)) (observedRationalFacet a seed g T)
  let v := rationalFacetCoefficients pts g.1
  have hcast := funext (cast_observedRationalFacet respond a seed g T)
  change (fun i ↦ ratVector (pts i)) = _ at hcast
  have heq := cast_rationalFacetCoefficients pts g.1
  rw [hcast] at heq
  change (facetDesignMatrix _ g.1).det≠0 at hdevDet
  have hdetQ : (rationalFacetDesign pts g.1).det≠0 := by
    apply (rationalFacetDet_ne_iff pts g.1).2
    rw [hcast]
    exact hdevDet
  have hclose : ‖ratVector v-w‖≤(L:ℝ)*ε := by
    have hraw : dist (ratVector v) w≤(L:ℝ)*ε := by
      unfold v
      rw [heq,← htrue]
      exact hdevClose
    simpa only [dist_eq_norm] using hraw
  have hmarg : (2*(L:ℝ)+1)*ε < |facetResidual w g.1 q| := by
    rw [mul_comm]
    apply (lt_div_iff₀ (by positivity : 0<2*(L:ℝ)+1)).mp
    exact hT.trans_le (min_le_right _ _)
  have hsMargin : 2*‖ratVector v-w‖ < |facetResidual w g.1 q| := by
    nlinarith [pow_nonneg (horizonRatio_positive T).le (d+3)]
  refine ⟨hdetQ,fun x hx ↦ ?_⟩
  change |((rationalNormalizedFacet v g.1 seed).2:ℝ) -
     (∑ i,((rationalNormalizedFacet v g.1 seed).1 i:ℝ)*x i)-c*f j x|≤_
  rw [cast_rationalNormalizedFacet_slack,← hcEq x]
  exact (orientedNormalizedFacet_error _ _ _ q x hqD hx hsMargin).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hclose (by positivity))

#print axioms eventually_horizonPow_lt
#print axioms goodRationalFacetGroup_rate
end
end JointPriorBiasPersuasion
