import MathProofs.PersuasionRationalTrialData
import MathProofs.PersuasionHorizonCertificate
import MathProofs.PersuasionPassingCellContraction

/-! A finite rational candidate with the published inward shifts on
both learned facets and the simplex's own normalized facets. The
decoded template seed must pass all these inequalities strictly, which
is a constructive, stronger test of full dimension. -/
namespace JointPriorBiasPersuasion
open Set Matrix
variable {d m : ℕ}

def rationalHorizonRatio (T : ℕ) : ℚ := ((T+1:ℕ):ℚ)⁻¹

@[simp] theorem cast_rationalHorizonRatio (T : ℕ) : (rationalHorizonRatio T:ℝ)=horizonRatio T := by
  simp [rationalHorizonRatio,horizonRatio]

def rationalInset (d T : ℕ) : ℚ := rationalHorizonRatio T^(d+2)

theorem rationalInset_pos (d T : ℕ) : 0<rationalInset d T := by
  unfold rationalInset rationalHorizonRatio
  positivity

abbrev RationalRow (d : ℕ) := (Fin d → ℚ) × ℚ

def candidateMatrix (v : Fin m → RationalRow d) :
    Matrix ((Fin d ⊕ Unit) ⊕ Fin m) (Fin d) ℚ := chartRows (Matrix.of fun j ↦ (v j).1)

def candidateTarget (v : Fin m → RationalRow d) (δ : ℚ) :
    (Fin d ⊕ Unit) ⊕ Fin m → ℚ :=
  fun j ↦ chartTargets (d:=d) (fun i ↦ (v i).2) j - δ

def tightenedChartCandidate (v : Fin m → RationalRow d) (δ : ℚ) : Set (Fin d → ℝ) :=
  fittedChartPolytope (candidateMatrix v) (candidateTarget v δ)

def rationalRowsStrictAt {J : Type*} [Fintype J] (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (q : Fin d → ℚ) : Prop := ∀ j, (A *ᵥ q) j < b j

instance {J : Type*} [Fintype J] (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (q : Fin d → ℚ) :
    Decidable (rationalRowsStrictAt A b q) := inferInstanceAs (Decidable (∀ j, (A *ᵥ q) j < b j))

def candidateSeedPasses (v : Fin m → RationalRow d) (δ : ℚ) (q : Fin d → ℚ) : Prop :=
  rationalOpenChart q ∧ rationalRowsStrictAt (candidateMatrix v) (candidateTarget v δ) q

instance (v : Fin m → RationalRow d) (δ : ℚ) (q : Fin d → ℚ) :
    Decidable (candidateSeedPasses v δ q) :=
  inferInstanceAs (Decidable (rationalOpenChart q ∧
    rationalRowsStrictAt (candidateMatrix v) (candidateTarget v δ) q))

theorem tightenedChartCandidate_iff (v : Fin m → RationalRow d) (δ : ℚ) (x : Fin d → ℝ) :
    x ∈ tightenedChartCandidate v δ ↔ x ∈ coordinateSimplex d ∧
      (∀ i, (δ:ℝ)≤x i) ∧ ∑ i,x i≤1-(δ:ℝ) ∧
      ∀ j, rationalRowsReal (Matrix.of (fun i ↦ (v i).1)) j x≤((v j).2:ℝ)-(δ:ℝ) := by
  rw [tightenedChartCandidate,fittedChartPolytope_iff]
  apply and_congr_right
  intro _
  change (∀ j, rationalRowsReal (candidateMatrix v) j x ≤ (candidateTarget v δ j:ℝ)) ↔ _
  constructor
  · intro h
    refine ⟨fun i ↦ ?_,?_,fun j ↦ ?_⟩
    · have H := h (.inl (.inl i))
      simp only [candidateMatrix,candidateTarget,chartRows_value_coordinate,chartTargets,Rat.cast_sub,
        Rat.cast_zero] at H
      linarith
    · simpa [candidateMatrix,candidateTarget,chartTargets] using h (.inl (.inr ()))
    · simpa [candidateMatrix,candidateTarget,chartTargets] using h (.inr j)
  · rintro ⟨hx,hsm,ha⟩ ((i|j)|k)
    · simp only [candidateMatrix,candidateTarget,chartRows_value_coordinate,chartTargets,
        Rat.cast_sub,Rat.cast_zero]
      linarith [hx i]
    · cases j
      simpa [candidateMatrix,candidateTarget,chartTargets] using hsm
    · simpa [candidateMatrix,candidateTarget,chartTargets] using ha k

theorem cast_rationalRows_strict {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (q : Fin d → ℚ) :
    rationalRowsStrictAt A b q ↔ ∀ j, rationalRowsReal A j (ratVector q) < (b j:ℝ) := by
  unfold rationalRowsStrictAt
  apply forall_congr'
  intro j
  rw [rationalRowsReal_eq]
  have h : ((A *ᵥ q) j:ℝ)=(A.map (Rat.castHom ℝ) *ᵥ ratVector q) j :=
    RingHom.map_mulVec (Rat.castHom ℝ) A q j
  rw [← h]
  exact_mod_cast Iff.rfl

theorem candidateSeedPasses_interior (v : Fin m → RationalRow d) (δ : ℚ) (q : Fin d → ℚ)
    (hq : candidateSeedPasses v δ q) :
    ratVector q ∈ interior (tightenedChartCandidate v δ) := by
  let A := candidateMatrix v
  let b := candidateTarget v δ
  let U := openCoordinateSimplex d ∩ (⋂ j, {x | rationalRowsReal A j x < (b j:ℝ)})
  have hU : IsOpen U := (openCoordinateSimplex_isOpen d).inter
    (isOpen_iInter_of_finite (fun j ↦ isOpen_lt
      (rationalRowsReal A j).continuous_of_finiteDimensional continuous_const))
  have hu : U ⊆ tightenedChartCandidate v δ := by
    rintro x ⟨hx,hj⟩
    rw [tightenedChartCandidate,fittedChartPolytope_iff]
    refine ⟨openChart_subset_closed d hx,fun j ↦ ?_⟩
    exact (mem_iInter.mp hj j).le
  apply interior_maximal hu hU
  exact ⟨(rationalOpenChart_iff q).mp hq.1,mem_iInter.mpr
    ((cast_rationalRows_strict A b q).mp hq.2)⟩

def tightenedChartVertices (v : Fin m → RationalRow d) (δ : ℚ) : Finset (Fin d → ℚ) :=
  candidateVertexList (candidateMatrix v) (candidateTarget v δ)

theorem tightenedChartVertices_exact (v : Fin m → RationalRow d) (δ : ℚ) :
    castVertex '' (tightenedChartVertices v δ : Set (Fin d → ℚ)) =
      (tightenedChartCandidate v δ).extremePoints ℝ :=
  exact_candidateVertexList _ _

theorem tightenedChartVertices_sound (v : Fin m → RationalRow d) (δ : ℚ)
    {C : Set (Fin d → ℝ)} (hC : Convex ℝ C)
    (h : ∀ q∈tightenedChartVertices v δ, ratVector q ∈ C) :
    tightenedChartCandidate v δ ⊆ C := chart_certificate_sound _ _ hC h

theorem tightenedChartVertices_in_chart (v : Fin m → RationalRow d) (δ : ℚ)
    (q : Fin d → ℚ) (hq : q ∈ tightenedChartVertices v δ) :
    ratVector q∈coordinateSimplex d := by
  have h : castVertex q∈ (tightenedChartCandidate v δ).extremePoints ℝ := by
    rw [← tightenedChartVertices_exact]
    exact ⟨q,hq,rfl⟩
  exact ((tightenedChartCandidate_iff _ _ _).1 (extremePoints_subset h)).1

theorem candidateVertexList_card_le {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K (Fin d) ℚ) (b : K → ℚ) :
    (candidateVertexList A b).card ≤ 2^(d+1+Fintype.card K) := by
  unfold candidateVertexList
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ (Finset.univ.powerset : Finset (Finset ((Fin d ⊕ Unit) ⊕ K))), 1 := by
      apply Finset.sum_le_sum
      intro s _
      cases certifiedRationalVertex (chartRows A) (chartTargets b) s <;> simp
    _ = _ := by simp [Fintype.card_sum]

theorem tightenedChartVertices_card_le (v : Fin m → RationalRow d) (δ : ℚ) :
    (tightenedChartVertices v δ).card ≤ 2^(d+1+(d+1+m)) := by
  simpa [tightenedChartVertices,Fintype.card_sum] using
    candidateVertexList_card_le (candidateMatrix v) (candidateTarget v δ)

#print axioms candidateSeedPasses_interior
#print axioms tightenedChartVertices_sound
#print axioms tightenedChartVertices_in_chart
#print axioms tightenedChartVertices_card_le
end JointPriorBiasPersuasion
