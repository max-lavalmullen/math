import MathProofs.PersuasionCommonSeedFacetTemplate
import MathProofs.PersuasionProbePlanExecution

/-! Semantic bridge between the receiver's queried labels, the true
retained facet exit, and the exact rational numerical bisection error.
At the exit itself either Bool answer is permitted. -/
namespace JointPriorBiasPersuasion
open Set Metric
open scoped BigOperators
noncomputable section

theorem coordinateSimplex_convex (d : ℕ) : Convex ℝ (coordinateSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  change (∑ i : Fin d, (a*x i+b*y i)) ≤ 1
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]

theorem openChart_subset_closed (d : ℕ) : openCoordinateSimplex d ⊆ coordinateSimplex d :=
  fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le,hx.2.le⟩

theorem true_label_cut_at_retained_facet {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (rows : Finset J) (j : J) (hj : j∈rows)
    (hrows : keepAffineComparisons (coordinateSimplex d) f rows=
      keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (label : (Fin d → ℝ) → Bool)
    (hsound : ∀ x∈coordinateSimplex d, label x=true →
      x∈keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (hstrict : ∀ x∈coordinateSimplex d, (∀ k, 0 < f k x) → label x=true)
    (seed endpoint : Fin d → ℝ) (hseed : seed∈coordinateSimplex d) (he : endpoint∈coordinateSimplex d)
    (hseedwin : ∀ k, 0<f k seed) (heneg : f j endpoint<0)
    (r : ℝ) (hr : r∈Ioo (0:ℝ) 1)
    (hrj : f j (chord seed endpoint r)=0)
    (hrother : ∀ k∈rows.erase j, 0<f k (chord seed endpoint r)) :
    (∀ t∈Icc (0:ℝ) 1, t<r → label (chord seed endpoint t)=true) ∧
    (∀ t∈Icc (0:ℝ) 1, r<t → label (chord seed endpoint t)=false) := by
  have hFeas (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : chord seed endpoint t∈coordinateSimplex d :=
    coordinateSimplex_convex d hseed he (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hRmem : chord seed endpoint r ∈ keepAffineComparisons (coordinateSimplex d) f Finset.univ := by
    rw [← hrows]
    refine ⟨hFeas r ⟨hr.1.le,hr.2.le⟩,fun k hk ↦ ?_⟩
    by_cases hk' : k=j
    · rw [hk',hrj]
    · exact (hrother k (Finset.mem_erase.mpr ⟨hk',hk⟩)).le
  constructor
  · intro t ht htr
    apply hstrict _ (hFeas t ht)
    intro k
    let s := t/r
    have hs0 : 0≤s := div_nonneg ht.1 hr.1.le
    have hs1 : s<1 := (div_lt_one hr.1).2 htr
    have hEq : chord seed endpoint t=chord seed (chord seed endpoint r) s := by
      funext i
      change (1-t)*seed i+t*endpoint i=(1-t/r)*seed i+(t/r)*((1-r)*seed i+r*endpoint i)
      field_simp [hr.1.ne'] <;> ring
    rw [hEq,chord,affine_interpolation]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs1) (hseedwin k))
      (mul_nonneg hs0 (hRmem.2 k (Finset.mem_univ _)))
  · intro t ht htr
    cases hlabel : label (chord seed endpoint t)
    · rfl
    · have hmem := hsound _ (hFeas t ht) hlabel
      rw [← hrows] at hmem
      have hpos := hmem.2 j hj
      have hD := mul_neg_of_pos_of_neg (sub_pos.mpr htr)
        (sub_neg.mpr (heneg.trans (hseedwin j)))
      rw [chord,affine_interpolation] at hrj hpos
      exfalso
      nlinarith

def clipCoordinateChord {d : ℕ} (seed endpoint : Fin d → ℝ) (q : ℚ) : Fin d → ℝ :=
  chord seed endpoint (max 0 (min 1 (q:ℝ)))

theorem clipped_label_cut {d : ℕ} (label : (Fin d → ℝ) → Bool) (seed endpoint : Fin d → ℝ)
    {r : ℝ} (hr : r∈Ioo (0:ℝ) 1)
    (hy : ∀ t∈Icc (0:ℝ) 1, t<r → label (chord seed endpoint t)=true)
    (hn : ∀ t∈Icc (0:ℝ) 1, r<t → label (chord seed endpoint t)=false) :
    (∀ q:ℚ, (q:ℝ)<r → label (clipCoordinateChord seed endpoint q)=true) ∧
      (∀ q:ℚ, r<(q:ℝ) → label (clipCoordinateChord seed endpoint q)=false) := by
  have hmem (q:ℚ) : max 0 (min 1 (q:ℝ))∈Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  exact ⟨fun q h ↦ hy _ (hmem q) (max_lt hr.1 ((min_le_right _ _).trans_lt h)),
    fun q h ↦ hn _ (hmem q) ((lt_min hr.2 h).trans_le (le_max_right _ _))⟩

theorem chart_chord_param_dist_le {d : ℕ} (seed endpoint : Fin d → ℝ)
    (hseed : seed∈coordinateSimplex d) (he : endpoint∈coordinateSimplex d) (s t : ℝ) :
    dist (chord seed endpoint s) (chord seed endpoint t) ≤ |s-t| := by
  have hb (x : Fin d → ℝ) (hx : x∈coordinateSimplex d) (i : Fin d) : x i≤1 :=
    (Finset.single_le_sum (fun k _ ↦ hx.1 k) (Finset.mem_univ i)).trans hx.2
  rw [dist_eq_norm]
  have eq : chord seed endpoint s-chord seed endpoint t=(s-t) • (endpoint-seed) := by
    funext i
    change (1-s)*seed i+s*endpoint i-((1-t)*seed i+t*endpoint i)=(s-t)*(endpoint i-seed i)
    ring
  rw [eq,norm_smul,Real.norm_eq_abs]
  have hnorm : ‖endpoint-seed‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
    intro i
    change ‖endpoint i-seed i‖≤1
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hseed.1 i,he.1 i,hb seed hseed i,hb endpoint he i]
  exact (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)).trans (by rw [mul_one])

theorem queried_facet_approximation_error {d : ℕ} (label : (Fin d → ℝ) → Bool)
    (seed endpoint : Fin d → ℝ) (hseed : seed∈coordinateSimplex d) (he : endpoint∈coordinateSimplex d)
    {r : ℝ} (hr : r∈Ioo (0:ℝ) 1)
    (hy : ∀ t∈Icc (0:ℝ) 1, t<r → label (chord seed endpoint t)=true)
    (hn : ∀ t∈Icc (0:ℝ) 1, r<t → label (chord seed endpoint t)=false)
    (T : ℕ) :
    let out := QueryPlan.eval label (rationalBisection (clipCoordinateChord seed endpoint) 0 1
      (horizonBisectionQueries d T))
    dist (chord seed endpoint (out.1:ℝ)) (chord seed endpoint r) ≤
      ((T+1:ℕ):ℝ)⁻¹ ^ (d+3) := by
  dsimp only
  let N := horizonBisectionQueries d T
  let out := QueryPlan.eval label (rationalBisection (clipCoordinateChord seed endpoint) 0 1 N)
  obtain ⟨hyes,hno⟩ := clipped_label_cut label seed endpoint hr hy hn
  obtain ⟨hlo,hhi⟩ := rationalBisection_straddles (clipCoordinateChord seed endpoint)
    label r hyes hno 0 1 (by simpa using hr.1.le) (by simpa using hr.2.le) N
  have hwidth : (out.2:ℝ)-(out.1:ℝ)=1/2^N := by
    have h := rationalBisection_width (clipCoordinateChord seed endpoint) label 0 1 N
    change out.2-out.1=(1-0)/2^N at h
    have hc := congrArg (fun q : ℚ ↦ (q:ℝ)) h
    push_cast at hc
    simpa using hc
  have htol := horizonBisection_precision d T
  change dist (chord seed endpoint (out.1:ℝ)) (chord seed endpoint r) ≤ _
  refine (chart_chord_param_dist_le seed endpoint hseed he _ _).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  change 1/2^N ≤ _ at htol
  linarith

#print axioms true_label_cut_at_retained_facet
#print axioms chart_chord_param_dist_le
#print axioms queried_facet_approximation_error

end
end JointPriorBiasPersuasion
