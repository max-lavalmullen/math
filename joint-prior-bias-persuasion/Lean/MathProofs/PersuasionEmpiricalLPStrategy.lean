import MathProofs.PersuasionFeasibleTemplateTrial

/-! The exploitation choice uses only the observed rational certificate,
the empirical state frequencies, and the known sender objective. A
maximizer is selected among the exact rational feasible vertices. -/
namespace JointPriorBiasPersuasion
open Matrix Set
noncomputable section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

def flatSenderObjective (μhat : Fin (d+1) → ℝ) (s : A → Fin (d+1) → ℝ) :
    (LPVariables A d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, μhat i * ∑ a, x (a,i)*s a i
  map_add' x y := by
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' k x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem flatSenderObjective_eq (μhat : Fin (d+1) → ℝ) (s : A → Fin (d+1) → ℝ)
    (x : LPVariables A d → ℝ) :
    flatSenderObjective μhat s x=directSenderObjective μhat s (directFromFlat x) := by
  unfold directSenderObjective
  rfl

def selectedBatchLPRows (r : TrialBatch A d) (T : ℕ) :
    Matrix (LearnedLPIndex (fun a ↦ (selectBatchCandidate r a).1) d) (LPVariables A d) ℚ :=
  certifiedLPRows _ (fun a ↦ (selectBatchCandidate r a).2) (rationalInset d T)

def selectedBatchLPTarget (r : TrialBatch A d) :
    LearnedLPIndex (fun a ↦ (selectBatchCandidate r a).1) d → ℚ :=
  certifiedLPTargets _

theorem selectedBatchLPCompact (r : TrialBatch A d) (T : ℕ) :
    IsCompact (rationalPolytope (selectedBatchLPRows r T) (selectedBatchLPTarget r)) :=
  exactCertifiedLP_compact _ _ _

theorem selectedBatchLPFeasible (r : TrialBatch A d) (T : ℕ) (h : trialBatchLPFeasible r T=true) :
    (rationalPolytope (selectedBatchLPRows r T) (selectedBatchLPTarget r)).Nonempty :=
  (exactLPFeasibility_iff _ _ (selectedBatchLPCompact r T)).mp h

theorem selectedBatchLP_iff (r : TrialBatch A d) (T : ℕ) (hT : rationalInset d T<1)
    (x : LPVariables A d → ℝ) :
    x∈rationalPolytope (selectedBatchLPRows r T) (selectedBatchLPTarget r) ↔
      directFromFlat x∈learnedDirectSet (contractedBatchLikelihood r T) := by
  rw [selectedBatchLPRows,selectedBatchLPTarget,exactCertifiedLP_iff]
  have h : contractedLearnedCells (fun a ↦ (selectBatchCandidate r a).1)
      (fun a ↦ (selectBatchCandidate r a).2) (rationalInset d T)=contractedBatchLikelihood r T := by
    funext a
    unfold contractedLearnedCells contractedBatchLikelihood contractedBatchBody
    rw [contractedCandidate_body _ _ hT,selectedCandidate_body]
  rw [h]

def selectedLPVertex (r : TrialBatch A d) (T : ℕ) (μhat : Fin (d+1) → ℝ) (s : A → Fin (d+1) → ℝ)
    (h : trialBatchLPFeasible r T=true) : LPVariables A d → ℚ :=
  Classical.choose (exactLPLinearMax_at_rationalVertex _ _ (selectedBatchLPCompact r T)
    (selectedBatchLPFeasible r T h) (flatSenderObjective μhat s))

theorem selectedLPVertex_spec (r : TrialBatch A d) (T : ℕ)
    (μhat : Fin (d+1) → ℝ) (s : A → Fin (d+1) → ℝ) (h : trialBatchLPFeasible r T=true) :
    let z := selectedLPVertex r T μhat s h
    castVertex z∈rationalPolytope (selectedBatchLPRows r T) (selectedBatchLPTarget r) ∧
      ∀ x∈rationalPolytope (selectedBatchLPRows r T) (selectedBatchLPTarget r),
        flatSenderObjective μhat s x≤flatSenderObjective μhat s (castVertex z) := by
  let H := Classical.choose_spec (exactLPLinearMax_at_rationalVertex _ _ (selectedBatchLPCompact r T)
    (selectedBatchLPFeasible r T h) (flatSenderObjective μhat s))
  refine ⟨?_,H.2⟩
  apply extremePoints_subset (𝕜:=ℝ)
  rw [← exactLPVertices_image]
  exact ⟨_,H.1,rfl⟩

def empiricalBatchStrategy (r : TrialBatch A d) (T : ℕ) (μhat : Fin (d+1) → ℝ) (s : A → Fin (d+1) → ℝ) :
    Option (A → Fin (d+1) → ℝ) :=
  if h : trialBatchLPFeasible r T=true then some (directFromFlat (castVertex (selectedLPVertex r T μhat s h)))
  else none

theorem empiricalBatchStrategy_spec (r : TrialBatch A d) (T : ℕ)
    (hT : rationalInset d T<1) (μhat : Fin (d+1) → ℝ) (s : A → Fin (d+1) → ℝ)
    (h : trialBatchLPFeasible r T=true) :
    ∃ z, empiricalBatchStrategy r T μhat s=some z ∧
      z∈learnedDirectSet (contractedBatchLikelihood r T) ∧
      ∀ x∈learnedDirectSet (contractedBatchLikelihood r T),
        directSenderObjective μhat s x≤directSenderObjective μhat s z := by
  let z := directFromFlat (castVertex (selectedLPVertex r T μhat s h))
  have hz := selectedLPVertex_spec r T μhat s h
  refine ⟨z,by simp [empiricalBatchStrategy,h,z],(selectedBatchLP_iff r T hT _).mp hz.1,?_⟩
  intro x hx
  let f : LPVariables A d → ℝ := fun p ↦ x p.1 p.2
  have hF : f∈rationalPolytope (selectedBatchLPRows r T) (selectedBatchLPTarget r) :=
    (selectedBatchLP_iff r T hT f).mpr hx
  have H := hz.2 f hF
  simpa only [flatSenderObjective_eq] using H

#print axioms selectedLPVertex_spec
#print axioms empiricalBatchStrategy_spec
end
end JointPriorBiasPersuasion
