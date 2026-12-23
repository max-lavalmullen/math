import MathProofs.PersuasionLearnedDirectFeasibility

/-! The policy can enumerate labels in the known full action set without
being told which are relevant. If a certified batch omits the other
labels, their empty learned cells force zero columns. Restricting the
LP without changing either feasibility or payoff is analysis only. -/
namespace JointPriorBiasPersuasion
open Set
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A] [Nonempty I]

def extendRelevantDirect (S : Finset A) (x : S → I → ℝ) (a : A) : I → ℝ :=
  if h : a∈S then x ⟨a,h⟩ else 0

def restrictRelevantDirect (S : Finset A) (x : A → I → ℝ) : S → I → ℝ :=
  fun a ↦ x a.val

theorem restrict_extend_relevant (S : Finset A) (x : S → I → ℝ) :
    restrictRelevantDirect S (extendRelevantDirect S x)=x := by
  funext a
  simp [restrictRelevantDirect,extendRelevantDirect,a.prop]

theorem extend_restrict_relevant (S : Finset A) (x : A → I → ℝ)
    (h : ∀ a∉S,x a=0) : extendRelevantDirect S (restrictRelevantDirect S x)=x := by
  funext a
  by_cases ha : a∈S
  · simp [extendRelevantDirect,restrictRelevantDirect,ha]
  · simp [extendRelevantDirect,ha,h a ha]

theorem sum_extendRelevant (S : Finset A) (x : S → I → ℝ) (i : I) (f : A → ℝ) :
    (∑ a,extendRelevantDirect S x a i*f a) = ∑ a : S,x a i*f a.val := by
  classical
  calc
    _ = ∑ a∈S,extendRelevantDirect S x a i*f a := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
      simp [extendRelevantDirect,ha]
    _ = ∑ a∈S.attach, extendRelevantDirect S x a.val i*f a.val :=
      (Finset.sum_attach _ _).symm
    _ = _ := by
      have h (a : S) : extendRelevantDirect S x a.val i*(f a.val)=x a i*f a.val := by
        simp [extendRelevantDirect,a.prop]
      simp only [h,Finset.attach_eq_univ]

theorem extendRelevantRows (S : Finset A) (x : S → I → ℝ) (hx : DirectRows x) :
    DirectRows (extendRelevantDirect S x) := by
  refine ⟨fun a i ↦ ?_,fun i ↦ ?_⟩
  · by_cases h : a∈S
    · simp only [extendRelevantDirect,dif_pos h]
      exact hx.1 ⟨a,h⟩ i
    · simp [extendRelevantDirect,h]
  · simpa using (sum_extendRelevant S x i (fun _ ↦ 1)).trans (by simpa using hx.2 i)

theorem extendRelevantPayoff (S : Finset A) (μ : I → ℝ) (s : A → I → ℝ) (x : S → I → ℝ) :
    directSenderObjective μ s (extendRelevantDirect S x)=
      directSenderObjective μ (fun a : S ↦ s a.val) x := by
  unfold directSenderObjective
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_extendRelevant]

theorem empty_cell_forces_zero_column (Q : A → Set (I → ℝ)) (x : A → I → ℝ)
    (hx : x∈learnedDirectSet Q) (a : A) (h : Q a=∅) : x a=0 := by
  have hz : columnTotal (x a)=0 := (hx.2 a).resolve_right (by simp [h])
  exact columnTotal_eq_zero_forces_zero (hx.1.1 a) hz

theorem extendRelevant_learned_iff (S : Finset A) (Q : A → Set (I → ℝ)) (x : S → I → ℝ) :
    extendRelevantDirect S x∈learnedDirectSet Q ↔
      x∈learnedDirectSet (fun a : S ↦ Q a.val) := by
  constructor
  · intro h
    refine ⟨⟨fun a i ↦ ?_,fun i ↦ ?_⟩,fun a ↦ ?_⟩
    · simpa [extendRelevantDirect,a.prop] using h.1.1 a.val i
    · have hi := h.1.2 i
      have H := sum_extendRelevant S x i (fun _ ↦ 1)
      simpa using H.symm.trans (by simpa using hi)
    · simpa [extendRelevantDirect,a.prop] using h.2 a.val
  · intro h
    refine ⟨extendRelevantRows S x h.1,fun a ↦ ?_⟩
    by_cases ha : a∈S
    · simpa [extendRelevantDirect,ha] using h.2 ⟨a,ha⟩
    · simp [extendRelevantDirect,ha,columnTotal]

theorem restrictRelevant_learned_iff (S : Finset A) (Q : A → Set (I → ℝ))
    (x : A → I → ℝ) (h : ∀ a∉S,Q a=∅) :
    x∈learnedDirectSet Q ↔
      restrictRelevantDirect S x∈learnedDirectSet (fun a : S ↦ Q a.val) ∧ (∀ a∉S,x a=0) := by
  constructor
  · intro hx
    have hz (a : A) (ha : a∉S) := empty_cell_forces_zero_column Q x hx a (h a ha)
    exact ⟨(extendRelevant_learned_iff S Q _).mp (by rwa [extend_restrict_relevant S x hz]),hz⟩
  · rintro ⟨hx,hz⟩
    exact extend_restrict_relevant S x hz ▸ (extendRelevant_learned_iff S Q _).mpr hx

theorem restrictedEmpirical_optimum (S : Finset A) (Q : A → Set (I → ℝ))
    (hQ : ∀ a∉S,Q a=∅) (x : A → I → ℝ) (hx : x∈learnedDirectSet Q)
    (μhat : I → ℝ) (s : A → I → ℝ)
    (hbest : ∀ z∈learnedDirectSet Q,directSenderObjective μhat s z≤directSenderObjective μhat s x) :
    ∀ v∈learnedDirectSet (fun a : S ↦ Q a.val),
      directSenderObjective μhat (fun a : S ↦ s a.val) v≤
        directSenderObjective μhat (fun a : S ↦ s a.val) (restrictRelevantDirect S x) := by
  intro v hv
  have hr := (restrictRelevant_learned_iff S Q x hQ).mp hx
  have h := hbest (extendRelevantDirect S v) ((extendRelevant_learned_iff S Q v).mpr hv)
  rw [extendRelevantPayoff] at h
  rw [← extendRelevantPayoff S μhat s (restrictRelevantDirect S x),extend_restrict_relevant S x hr.2]
  exact h

#print axioms empty_cell_forces_zero_column
#print axioms restrictRelevant_learned_iff
#print axioms restrictedEmpirical_optimum
end
end JointPriorBiasPersuasion
