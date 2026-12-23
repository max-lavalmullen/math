import MathProofs.PersuasionExecutableCellTrial
import MathProofs.PersuasionActualCandidateMargins

/-! Eventual acceptance of the actual cell trial, not a hypothetical
fit. A fixed correct template group list passes rational validation,
the displayed fitted rows obey the horizon error, and every actual
queried vertex is a strict winner. -/
namespace JointPriorBiasPersuasion
open Set Filter Matrix
open scoped Topology
noncomputable section
variable {d : ℕ} {A J : Type*} [DecidableEq A] [Fintype J] [DecidableEq J]

def actualTrialPoints (respond : (Fin d → ℝ) → A) (a : A) (c : RationalCellTemplate d)
    (T : ℕ) (i : Fin c.2.length) : Fin d → Fin d → ℚ :=
  QueryPlan.eval (fun q ↦ respond (ratVector q)) (observedRationalFacet a c.1 (c.2.get i) T)

def actualTrialRow (respond : (Fin d → ℝ) → A) (a : A) (c : RationalCellTemplate d)
    (T : ℕ) (i : Fin c.2.length) : RationalRow d :=
  let g := c.2.get i
  rationalNormalizedFacet (rationalFacetCoefficients (actualTrialPoints respond a c T i) g.1) g.1 c.1

theorem executableTrial_returns_actual_rows
    (respond : (Fin d → ℝ) → A) (a : A) (cell : RationalCellTemplate d) (T : ℕ)
    (hgeom : rationalOpenChart cell.1 ∧ (templateEndpoints cell).all (fun q ↦ decide (rationalOpenChart q)))
    (hobs : respond (ratVector cell.1)=a ∧ ∀ q∈templateEndpoints cell, respond (ratVector q)≠a)
    (hdet : ∀ i : Fin cell.2.length,
      (rationalFacetDesign (actualTrialPoints respond a cell T i) (cell.2.get i).1).det≠0)
    (hseed : candidateSeedPasses (actualTrialRow respond a cell T) (rationalInset d T) cell.1)
    (hv : ∀ q∈tightenedChartVertices (actualTrialRow respond a cell T) (rationalInset d T),
      respond (ratVector q)=a) :
    QueryPlan.eval (fun q ↦ respond (ratVector q)) (executableCellTrial a cell T)=
      some ⟨cell.1,actualTrialRow respond a cell T,rationalInset d T⟩ := by
  rw [eval_executableCellTrial _ a cell T hgeom hobs,eval_rationalCellGeometry]
  let enc (g : RationalFacetGroup d) : Option (RationalRow d) :=
    let points := QueryPlan.eval (fun q ↦ respond (ratVector q)) (observedRationalFacet a cell.1 g T)
    if (rationalFacetDesign points g.1).det=0 then none
    else some (rationalNormalizedFacet (rationalFacetCoefficients points g.1) g.1 cell.1)
  let rs := cell.2.map enc
  change QueryPlan.eval _ (prepareCandidate a cell.1 T cell.2.length rs)=_
  have hLen : rs.length=cell.2.length := List.length_map _
  have hget (i : Fin cell.2.length) :
      rs.get (Fin.cast hLen.symm i)=some (actualTrialRow respond a cell T i) := by
    simp only [rs,List.get_eq_getElem,List.getElem_map]
    change enc (cell.2.get i)=_
    have hh := hdet i
    dsimp [actualTrialPoints] at hh
    simp [enc,actualTrialPoints,actualTrialRow,hh]
  have hAll : rs.all Option.isSome=true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    rw [← hi]
    have h := hget (Fin.cast hLen i)
    simpa using congrArg Option.isSome h
  unfold prepareCandidate
  rw [dif_pos ⟨hLen,hAll⟩]
  have hEq : (fun i : Fin cell.2.length ↦ resolvedRows rs (Fin.cast hLen.symm i)) =
      actualTrialRow respond a cell T := by
    funext i
    change (rs.get (Fin.cast hLen.symm i)).getD _ = _
    rw [hget i]
    rfl
  simp only [hEq]
  exact (eval_verifyCandidateVertices _ a _).mpr ⟨hseed,hv⟩

theorem goodCellTrial_passes_eventually
    (respond : (Fin d → ℝ) → A) (a : A)
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (retained : Finset J)
    (cell : RationalCellTemplate d) (index : Fin cell.2.length → J)
    (hret : ∀ j, j∈retained ↔ ∃ i, index i=j)
    (hrows : keepAffineComparisons (coordinateSimplex d) f retained=
      keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (hsound : ∀ x∈coordinateSimplex d, respond x=a →
      x∈keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (hstrict : ∀ x∈coordinateSimplex d, (∀ k, 0<f k x) → respond x=a)
    (hseed : rationalOpenChart cell.1) (hwin : ∀ k, 0<f k (ratVector cell.1))
    (hgood : ∀ i, correctFacetGroup retained f (index i) cell.1 (cell.2.get i)) :
    ∃ K>0, ∀ᶠ T : ℕ in atTop,
      let r : RationalTrialCandidate d cell.2.length :=
        ⟨cell.1,actualTrialRow respond a cell T,rationalInset d T⟩
      let θ := K*horizonRatio T^(d+2)
      let P := keepAffineComparisons (coordinateSimplex d) f Finset.univ
      QueryPlan.eval (fun q ↦ respond (ratVector q)) (executableCellTrial a cell T)=some r ∧
        θ∈Ioo (0:ℝ) 1 ∧ contractToward P (ratVector cell.1) θ⊆r.body ∧ r.body⊆P ∧
          (∀ x∈r.body, ∀ j, 0<f j x) := by
  have hj (i : Fin cell.2.length) : index i ∈ retained := (hret _).mpr ⟨i,rfl⟩
  have H (i : Fin cell.2.length) := goodRationalFacetGroup_rate respond a f retained
    (index i) (hj i) hrows hsound hstrict cell.1 hseed hwin (cell.2.get i) (hgood i)
  choose scale hscale C hC hRates using H
  have hCommon : ∀ᶠ T : ℕ in atTop, ∀ i : Fin cell.2.length,
      (rationalFacetDesign (actualTrialPoints respond a cell T i) (cell.2.get i).1).det≠0 ∧
      ∀ x∈coordinateSimplex d,
        |rationalRowSlack (actualTrialRow respond a cell T i) x-scale i*f (index i) x|≤
          C i * horizonRatio T^(d+3) := by
    rw [eventually_all]
    exact hRates
  let B := ∑ i,C i
  have hB : 0≤B := Finset.sum_nonneg fun i _ ↦ hC i
  have hBound : ∀ᶠ T : ℕ in atTop, ∀ x∈coordinateSimplex d, ∀ i,
      |rationalRowSlack (actualTrialRow respond a cell T i) x-scale i*f (index i) x|≤B*horizonRatio T^(d+3) := by
    filter_upwards [hCommon] with T hT
    intro x hx i
    exact ((hT i).2 x hx).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ ↦ hC k) (Finset.mem_univ i))
      (pow_nonneg (horizonRatio_positive T).le _))
  obtain ⟨K,hK,hBodies⟩ := eventual_chartCandidate_sandwich f retained index hret hrows
    scale hscale cell.1 hseed hwin (actualTrialRow respond a cell) B hB hBound
  have hend (q : Fin d → ℚ) (hq : q∈templateEndpoints cell) :
       rationalOpenChart q ∧ respond (ratVector q)≠a := by
    obtain ⟨g,hg,k,rfl⟩ := (templateEndpoints_mem cell q).mp hq
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hg
    have hr := (hgood i).2.1 k
    rw [hi] at hr
    refine ⟨(rationalOpenChart_iff _).2 hr.1,fun hbad ↦ ?_⟩
    exact (not_lt_of_ge
      ((hsound _ (openChart_subset_closed d hr.1) hbad).2 (index i) (Finset.mem_univ _))) hr.2
  have hgeom : rationalOpenChart cell.1 ∧
      (templateEndpoints cell).all (fun q ↦ decide (rationalOpenChart q)) :=
    ⟨hseed,List.all_eq_true.mpr fun q hq ↦ decide_eq_true (hend q hq).1⟩
  have hobs : respond (ratVector cell.1)=a ∧ ∀ q∈templateEndpoints cell, respond (ratVector q)≠a :=
    ⟨hstrict _ (openChart_subset_closed d ((rationalOpenChart_iff cell.1).mp hseed)) hwin,
      fun q hq ↦ (hend q hq).2⟩
  refine ⟨K,hK,?_⟩
  filter_upwards [hCommon,hBodies] with T hAll hBod
  obtain ⟨hθ,hp,hh,hsub,hv⟩ := hBod
  refine ⟨executableTrial_returns_actual_rows respond a cell T hgeom hobs (fun i ↦ (hAll i).1) hp ?_,
    hθ,hh,hsub,hv⟩
  intro q hq
  have ht : castVertex q∈ (tightenedChartCandidate (actualTrialRow respond a cell T) (rationalInset d T)).extremePoints ℝ := by
    rw [← tightenedChartVertices_exact]
    exact ⟨q,hq,rfl⟩
  exact hstrict _ (tightenedChartVertices_in_chart _ _ _ hq) (hv _ (extremePoints_subset ht))

#print axioms executableTrial_returns_actual_rows
#print axioms goodCellTrial_passes_eventually
end
end JointPriorBiasPersuasion
