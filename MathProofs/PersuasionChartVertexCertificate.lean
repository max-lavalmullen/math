import MathProofs.PersuasionSimplexChart
import MathProofs.PersuasionRationalVertexEnumeration

/-! Exact rational vertex list for a fitted polytope in the actual
likelihood chart. It supplies both the finite query cap and the
soundness implication from all queried labels to the entire candidate. -/
namespace JointPriorBiasPersuasion
open Set Matrix
open scoped BigOperators Matrix
noncomputable section

theorem coordinateSimplex_isCompact (d : ℕ) : IsCompact (coordinateSimplex d) := by
  have hi : forgetLikelihoodCoordinate '' likelihoodSimplex (Fin (d+1)) = coordinateSimplex d := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      apply (lift_mem_likelihoodSimplex_iff _).1
      rwa [lift_forget_likelihood q hq.2]
    · intro x hx
      exact ⟨liftLikelihoodCoordinates x,(lift_mem_likelihoodSimplex_iff _).2 hx,forget_lift_likelihood x⟩
  rw [← hi]
  apply (isCompact_stdSimplex (ι:=Fin (d+1))).image
  exact continuous_pi fun i => continuous_apply i.succ

variable {d : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

/-- Coordinate nonnegativity rows, the missing-coordinate row, then
the candidate constraints supplied by the template. -/
def chartRows (A : Matrix K (Fin d) ℚ) : Matrix ((Fin d ⊕ Unit) ⊕ K) (Fin d) ℚ :=
  Matrix.of fun j i ↦ match j with
    | .inl (.inl k) => if k=i then -1 else 0
    | .inl (.inr _) => 1
    | .inr k => A k i

def chartTargets (b : K → ℚ) : (Fin d ⊕ Unit) ⊕ K → ℚ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr k => b k

def fittedChartPolytope (A : Matrix K (Fin d) ℚ) (b : K → ℚ) : Set (Fin d → ℝ) :=
  rationalPolytope (chartRows A) (chartTargets (d:=d) b)

@[simp] theorem chartRows_value_coordinate (A : Matrix K (Fin d) ℚ) (x : Fin d → ℝ) (i : Fin d) :
    rationalRowsReal (chartRows A) (.inl (.inl i)) x = -x i := by
  classical
  rw [rationalRowsReal_eq,Matrix.mulVec,dotProduct]
  simp only [chartRows,Matrix.map_apply,Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

@[simp] theorem chartRows_value_sum (A : Matrix K (Fin d) ℚ) (x : Fin d → ℝ) :
    rationalRowsReal (chartRows A) (.inl (.inr ())) x = ∑ i,x i := by
  rw [rationalRowsReal_eq,Matrix.mulVec,dotProduct]
  simp [chartRows,Matrix.map_apply]

@[simp] theorem chartRows_value_extra (A : Matrix K (Fin d) ℚ) (x : Fin d → ℝ) (j : K) :
    rationalRowsReal (chartRows A) (.inr j) x=rationalRowsReal A j x := rfl

theorem fittedChartPolytope_iff (A : Matrix K (Fin d) ℚ) (b : K → ℚ) (x : Fin d → ℝ) :
    x ∈ fittedChartPolytope A b ↔ x ∈ coordinateSimplex d ∧ x ∈ rationalPolytope A b := by
  constructor
  · intro h
    have hi (j : (Fin d ⊕ Unit) ⊕ K) := h j
    refine ⟨⟨fun i ↦ ?_,?_⟩,fun j ↦ ?_⟩
    · have H := hi (.inl (.inl i))
      simp only [chartRows_value_coordinate,chartTargets,Rat.cast_zero] at H
      linarith
    · simpa only [chartRows_value_sum,chartTargets,Rat.cast_one] using hi (.inl (.inr ()))
    · exact hi (.inr j)
  · rintro ⟨hD,h⟩ i
    change rationalRowsReal (chartRows A) i x ≤ (chartTargets b i:ℝ)
    rcases i with (i|i)
    · rcases i with (i|i)
      · simp only [chartRows_value_coordinate,chartTargets,Rat.cast_zero]
        linarith [hD.1 i]
      · cases i
        simpa only [chartRows_value_sum,chartTargets,Rat.cast_one] using hD.2
    · exact h i

theorem rationalPolytope_closed (A : Matrix K (Fin d) ℚ) (b : K → ℚ) :
    IsClosed (rationalPolytope A b) := by
  have e : rationalPolytope A b = ⋂ j : K, {x | rationalRowsReal A j x ≤ (b j:ℝ)} := by
    ext x
    simp [rationalPolytope,finiteHalfspacePolytope]
  rw [e]
  exact isClosed_iInter (fun j ↦ isClosed_le (rationalRowsReal A j).continuous_of_finiteDimensional continuous_const)

theorem fittedChartPolytope_compact (A : Matrix K (Fin d) ℚ) (b : K → ℚ) :
    IsCompact (fittedChartPolytope A b) := by
  exact (coordinateSimplex_isCompact d).of_isClosed_subset
    (rationalPolytope_closed (chartRows A) (chartTargets b))
    (fun x hx ↦ ((fittedChartPolytope_iff A b x).1 hx).1)

/-- Duplicated vertices from different tight sets are removed with a finite
union. Every candidate is obtained by checking a rational linear system. -/
def candidateVertexList (A : Matrix K (Fin d) ℚ) (b : K → ℚ) : Finset (Fin d → ℚ) :=
  (Finset.univ.powerset : Finset (Finset ((Fin d ⊕ Unit) ⊕ K))).biUnion fun rows ↦
    match certifiedRationalVertex (chartRows A) (chartTargets b) rows with
    | none => ∅
    | some q => {q}

theorem mem_candidateVertexList (A : Matrix K (Fin d) ℚ) (b : K → ℚ) (q : Fin d → ℚ) :
    q ∈ candidateVertexList A b ↔
      ∃ rows, certifiedRationalVertex (chartRows A) (chartTargets b) rows=some q := by
  simp only [candidateVertexList,Finset.mem_biUnion,Finset.mem_powerset,
    Finset.subset_univ,true_and]
  apply exists_congr
  intro rows
  cases h : certifiedRationalVertex (chartRows A) (chartTargets b) rows <;> simp [eq_comm]

theorem exact_candidateVertexList (A : Matrix K (Fin d) ℚ) (b : K → ℚ) :
    castVertex '' (candidateVertexList A b : Set (Fin d → ℚ)) =
      (fittedChartPolytope A b).extremePoints ℝ := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨s,hs⟩ := (mem_candidateVertexList A b q).1 hq
    exact rationally_enumerated_point_is_extreme _ _ s q hs
  · intro hx
    obtain ⟨s,q,hq,rfl⟩ := extremePoint_found_by_rational_enumeration _ _ x hx
    exact ⟨q,(mem_candidateVertexList A b q).2 ⟨s,hq⟩,rfl⟩

theorem chart_certificate_sound (A : Matrix K (Fin d) ℚ) (b : K → ℚ) {C : Set (Fin d → ℝ)}
    (hC : Convex ℝ C) (hlabel : ∀ q ∈ candidateVertexList A b, castVertex q ∈ C) :
    fittedChartPolytope A b ⊆ C := by
  refine all_vertex_labels_certify_convex_inclusion (rationalRowsReal (chartRows A))
    (fun i ↦ (chartTargets (d:=d) b i:ℝ)) (fittedChartPolytope_compact A b) hC ?_
  change (fittedChartPolytope A b).extremePoints ℝ ⊆ C
  rw [← exact_candidateVertexList A b]
  rintro _ ⟨q,hq,rfl⟩
  exact hlabel q hq

#print axioms coordinateSimplex_isCompact
#print axioms fittedChartPolytope_compact
#print axioms exact_candidateVertexList
#print axioms chart_certificate_sound

end
end JointPriorBiasPersuasion
