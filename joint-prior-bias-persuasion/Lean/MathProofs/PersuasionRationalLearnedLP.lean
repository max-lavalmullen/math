import MathProofs.PersuasionChartConeRows
import MathProofs.PersuasionExactRationalLinearProgram
import Mathlib.Data.Sigma.Basic

/-! One flattened rational LP for the actual certified contracting
cells. Statewise row sums are enforced in both directions. The
homogeneous recommendation rows are exact, including zero columns. -/
namespace JointPriorBiasPersuasion
open Set Matrix
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

abbrev LPVariables (A : Type*) (d : ℕ) := A × Fin (d+1)
abbrev CellRowIndex (d m : ℕ) := (Fin d ⊕ Unit) ⊕ ((Fin d ⊕ Unit) ⊕ Fin m)
abbrev LearnedLPIndex (m : A → ℕ) (d : ℕ) :=
  (LPVariables A d ⊕ (Fin (d+1) ⊕ Fin (d+1))) ⊕ (Σ a,CellRowIndex d (m a))

instance certifiedCellRowSigmaDecEq (m : A → ℕ) (d : ℕ) :
    DecidableEq (Σ a, CellRowIndex d (m a)) :=
  @Sigma.instDecidableEqSigma A (fun a ↦ CellRowIndex d (m a)) _ (fun _ ↦ inferInstance)

instance learnedLPIndexDecEq (m : A → ℕ) (d : ℕ) : DecidableEq (LearnedLPIndex m d) :=
  by
    letI : DecidableEq (Σ a, CellRowIndex d (m a)) := certifiedCellRowSigmaDecEq m d
    change DecidableEq ((LPVariables A d ⊕ (Fin (d+1) ⊕ Fin (d+1))) ⊕ (Σ a,CellRowIndex d (m a)))
    infer_instance

def certifiedLPRows (m : A → ℕ) (c : (a : A) → RationalTrialCandidate d (m a)) (θ : ℚ) :
    Matrix (LearnedLPIndex m d) (LPVariables A d) ℚ :=
  Matrix.of fun j k ↦ match j with
    | .inl (.inl v) => if v=k then -1 else 0
    | .inl (.inr (.inl i)) => if i=k.2 then 1 else 0
    | .inl (.inr (.inr i)) => if i=k.2 then -1 else 0
    | .inr ⟨a,r⟩ => if a=k.1 then homogenizeChartRow (contractedCandidateRows (c a))
        (contractedCandidateTargets (c a) θ) r k.2 else 0

def certifiedLPTargets (m : A → ℕ) : LearnedLPIndex m d → ℚ
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => 1
  | .inl (.inr (.inr _)) => -1
  | .inr _ => 0

def directFromFlat (x : LPVariables A d → ℝ) : A → Fin (d+1) → ℝ :=
  fun a i ↦ x (a,i)

noncomputable def contractedLearnedCells (m : A → ℕ)
    (c : (a : A) → RationalTrialCandidate d (m a)) (θ : ℚ) (a : A) :
    Set (Fin (d+1) → ℝ) :=
  liftLikelihoodCoordinates '' rationalPolytope (contractedCandidateRows (c a))
    (contractedCandidateTargets (c a) θ)

theorem certifiedLPRows_coord (m : A → ℕ) (c : (a : A) → RationalTrialCandidate d (m a))
    (θ : ℚ) (x : LPVariables A d → ℝ) (v : LPVariables A d) :
    rationalRowsReal (certifiedLPRows m c θ) (.inl (.inl v)) x= -x v := by
  rw [rationalRowsReal_eq,Matrix.mulVec,dotProduct]
  rw [Finset.sum_eq_single v]
  · simp [certifiedLPRows,Matrix.map_apply]
  · intro w _ hw
    simp [certifiedLPRows,Matrix.map_apply,Ne.symm hw]
  · simp

theorem certifiedLPRows_rowSum_pos (m : A → ℕ) (c : (a : A) → RationalTrialCandidate d (m a))
    (θ : ℚ) (x : LPVariables A d → ℝ) (i : Fin (d+1)) :
    rationalRowsReal (certifiedLPRows m c θ) (.inl (.inr (.inl i))) x=∑ a,x (a,i) := by
  rw [rationalRowsReal_eq,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single i]
  · simp [certifiedLPRows,Matrix.map_apply]
  · intro k _ hk
    simp [certifiedLPRows,Matrix.map_apply,Ne.symm hk]
  · simp

theorem certifiedLPRows_rowSum_neg (m : A → ℕ) (c : (a : A) → RationalTrialCandidate d (m a))
    (θ : ℚ) (x : LPVariables A d → ℝ) (i : Fin (d+1)) :
    rationalRowsReal (certifiedLPRows m c θ) (.inl (.inr (.inr i))) x= -(∑ a,x (a,i)) := by
  rw [rationalRowsReal_eq,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single i]
  · simp [certifiedLPRows,Matrix.map_apply]
  · intro k _ hk
    simp [certifiedLPRows,Matrix.map_apply,Ne.symm hk]
  · simp

theorem certifiedLPRows_cone (m : A → ℕ) (c : (a : A) → RationalTrialCandidate d (m a))
    (θ : ℚ) (x : LPVariables A d → ℝ) (a : A) (r : CellRowIndex d (m a)) :
    rationalRowsReal (certifiedLPRows m c θ) (.inr ⟨a,r⟩) x=
      ∑ i,(homogenizeChartRow (contractedCandidateRows (c a)) (contractedCandidateTargets (c a) θ) r i:ℝ)*x (a,i) := by
  rw [rationalRowsReal_eq,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp [certifiedLPRows,Matrix.map_apply]
  · intro b _ hb
    simp [certifiedLPRows,Matrix.map_apply,Ne.symm hb]
  · simp

theorem exactCertifiedLP_iff (m : A → ℕ) (c : (a : A) → RationalTrialCandidate d (m a))
    (θ : ℚ) (x : LPVariables A d → ℝ) :
    x∈rationalPolytope (certifiedLPRows m c θ) (certifiedLPTargets m) ↔
      directFromFlat x∈learnedDirectSet (contractedLearnedCells m c θ) := by
  constructor
  · intro h
    have hl (j : LearnedLPIndex m d) :
        rationalRowsReal (certifiedLPRows m c θ) j x≤(certifiedLPTargets m j:ℝ) := h j
    have hpos (a : A) (i : Fin (d+1)) : 0≤directFromFlat x a i := by
      have H := hl (.inl (.inl (a,i)))
      rw [certifiedLPRows_coord] at H
      simp only [certifiedLPTargets,Rat.cast_zero] at H
      exact neg_nonpos.mp H
    have heq (i : Fin (d+1)) : (∑ a,directFromFlat x a i)=1 := by
      have h₁ := hl (.inl (.inr (.inl i)))
      have h₂ := hl (.inl (.inr (.inr i)))
      rw [certifiedLPRows_rowSum_pos] at h₁
      rw [certifiedLPRows_rowSum_neg] at h₂
      simp only [certifiedLPTargets,Rat.cast_one,Rat.cast_neg] at h₁ h₂
      change (∑ a,x (a,i))=1
      linarith
    refine ⟨⟨hpos,heq⟩,fun a ↦ ?_⟩
    apply (homogenizeChartRows_iff _ _ _ rfl (directFromFlat x a) (hpos a)).mp
    intro j
    have H := hl (.inr ⟨a,j⟩)
    rw [certifiedLPRows_cone] at H
    simpa only [certifiedLPTargets,Rat.cast_zero,directFromFlat] using H
  · intro h j
    change rationalRowsReal (certifiedLPRows m c θ) j x≤(certifiedLPTargets m j:ℝ)
    rcases j with (j|j)
    · rcases j with (v|j)
      · rw [certifiedLPRows_coord]
        simpa only [certifiedLPTargets,Rat.cast_zero,directFromFlat] using neg_nonpos.mpr (h.1.1 v.1 v.2)
      · rcases j with (i|i)
        · rw [certifiedLPRows_rowSum_pos]
          simpa only [certifiedLPTargets,Rat.cast_one,directFromFlat] using (h.1.2 i).le
        · rw [certifiedLPRows_rowSum_neg]
          simpa only [certifiedLPTargets,Rat.cast_neg,Rat.cast_one,directFromFlat] using neg_le_neg (h.1.2 i).ge
    · rcases j with ⟨a,k⟩
      rw [certifiedLPRows_cone]
      simpa only [certifiedLPTargets,Rat.cast_zero,directFromFlat] using
        ((homogenizeChartRows_iff _ _ _ rfl (directFromFlat x a) (h.1.1 a)).mpr (h.2 a)) k

theorem exactCertifiedLP_compact (m : A → ℕ) (c : (a : A) → RationalTrialCandidate d (m a))
    (θ : ℚ) : IsCompact (rationalPolytope (certifiedLPRows m c θ) (certifiedLPTargets m)) := by
  refine (isCompact_Icc (a := (0:LPVariables A d → ℝ)) (b := 1)).of_isClosed_subset
    ?_ ?_
  · have E : rationalPolytope (certifiedLPRows m c θ) (certifiedLPTargets m) =
        ⋂ j, {x | rationalRowsReal (certifiedLPRows m c θ) j x ≤ (certifiedLPTargets m j:ℝ)} := by
      ext x; simp [finiteHalfspacePolytope]
    rw [E]
    exact isClosed_iInter fun j ↦ isClosed_le (rationalRowsReal (certifiedLPRows m c θ) j).continuous_of_finiteDimensional continuous_const
  · intro x hx
    have h := ((exactCertifiedLP_iff m c θ x).mp hx).1
    refine ⟨fun v ↦ h.1 v.1 v.2,fun v ↦ ?_⟩
    exact (Finset.single_le_sum (fun a _ ↦ h.1 a v.2) (Finset.mem_univ v.1)).trans_eq (h.2 v.2)

def exactCertifiedLPTest (m : A → ℕ) (c : (a : A) → RationalTrialCandidate d (m a))
    (θ : ℚ) : Bool := exactLPFeasibility (certifiedLPRows m c θ) (certifiedLPTargets m)

theorem exactCertifiedLPTest_iff (m : A → ℕ)
    (c : (a : A) → RationalTrialCandidate d (m a)) (θ : ℚ) :
    exactCertifiedLPTest m c θ=true ↔ (learnedDirectSet (contractedLearnedCells m c θ)).Nonempty := by
  unfold exactCertifiedLPTest
  rw [exactLPFeasibility_iff _ _ (exactCertifiedLP_compact m c θ)]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(exactCertifiedLP_iff m c θ x).mp hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨fun v ↦ x v.1 v.2,(exactCertifiedLP_iff m c θ _).mpr hx⟩

#print axioms exactCertifiedLP_iff
#print axioms exactCertifiedLP_compact
#print axioms exactCertifiedLPTest_iff
end JointPriorBiasPersuasion
