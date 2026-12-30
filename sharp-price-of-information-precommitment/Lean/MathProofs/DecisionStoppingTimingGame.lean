import MathProofs.DecisionStoppingTimingInterval
namespace DecisionStoppingTiming
noncomputable section

/-- The three relevant decisions at a first-signal cell: stop optimally,
or wait and use one of the two nonconstant binary classifiers. -/
def branch (l u z:ℝ) (i:Fin 3) : ℝ :=
  if i.val=0 then 0 else if i.val=1 then l-z else z-u

theorem branch_le (l u z:ℝ) (i:Fin 3) : branch l u z i ≤ distI l u z := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

/-- There is an optimal deterministic policy, even allowing all convex
combinations of contingent policies. The adversary is a single fixed
coupling parameter chosen ex ante, not re-selected after the first signal. -/
theorem pure_robust_saddle (l₀ u₀ l₁ u₁ L U:ℝ)
    (A:l₀ ≤ u₀) (B:l₁ ≤ u₁) (C:L ≤ U) :
    ∃ (i j:Fin 3) (z:ℝ), L ≤ z ∧ z ≤ U ∧
      (∀ t, L ≤ t → t ≤ U → intervalFloor l₀ u₀ l₁ u₁ L U ≤ branch l₀ u₀ t i+branch l₁ u₁ t j) ∧
      (∀ p q:Fin 3, branch l₀ u₀ z p+branch l₁ u₁ z q ≤ intervalFloor l₀ u₀ l₁ u₁ L U) := by
  obtain ⟨z,ZL,ZU,E⟩:=(distance_sum_min l₀ u₀ l₁ u₁ L U A B C).2
  have V(p q:Fin 3):branch l₀ u₀ z p+branch l₁ u₁ z q ≤ intervalFloor l₀ u₀ l₁ u₁ L U:=
    (add_le_add (branch_le _ _ _ _) (branch_le _ _ _ _)).trans_eq E
  let M:=intervalFloor l₀ u₀ l₁ u₁ L U
  have H:M=0 ∨ M=l₀-u₁ ∨ M=l₁-u₀ ∨ M=l₀-U ∨ M=l₁-U ∨ M=l₀+l₁-2*U ∨
      M=L-u₀ ∨ M=L-u₁ ∨ M=2*L-u₀-u₁ := by
    dsimp [M,intervalFloor]
    rcases max_choice (0) (max (l₀-u₁) (max (l₁-u₀) (max (l₀-U) (max (l₁-U) (max (l₀+l₁-2*U) (max (L-u₀) (max (L-u₁) (2*L-u₀-u₁)))))))) with h|h
    · exact Or.inl h
    · right; rw [h]
      rcases max_choice (l₀-u₁) (max (l₁-u₀) (max (l₀-U) (max (l₁-U) (max (l₀+l₁-2*U) (max (L-u₀) (max (L-u₁) (2*L-u₀-u₁))))))) with h|h
      · exact Or.inl h
      · right; rw [h]
        rcases max_choice (l₁-u₀) (max (l₀-U) (max (l₁-U) (max (l₀+l₁-2*U) (max (L-u₀) (max (L-u₁) (2*L-u₀-u₁)))))) with h|h
        · exact Or.inl h
        · right; rw [h]
          rcases max_choice (l₀-U) (max (l₁-U) (max (l₀+l₁-2*U) (max (L-u₀) (max (L-u₁) (2*L-u₀-u₁))))) with h|h
          · exact Or.inl h
          · right; rw [h]
            rcases max_choice (l₁-U) (max (l₀+l₁-2*U) (max (L-u₀) (max (L-u₁) (2*L-u₀-u₁)))) with h|h
            · exact Or.inl h
            · right; rw [h]
              rcases max_choice (l₀+l₁-2*U) (max (L-u₀) (max (L-u₁) (2*L-u₀-u₁))) with h|h
              · exact Or.inl h
              · right; rw [h]
                rcases max_choice (L-u₀) (max (L-u₁) (2*L-u₀-u₁)) with h|h
                · exact Or.inl h
                · right; rw [h]
                  rcases max_choice (L-u₁) (2*L-u₀-u₁) with h|h
                  · exact Or.inl h
                  · right; rw [h]
  suffices ∃ i j:Fin 3,∀ t,L ≤ t→t ≤ U→M ≤ branch l₀ u₀ t i+branch l₁ u₁ t j by
    obtain ⟨i,j,W⟩:=this
    exact ⟨i,j,z,ZL,ZU,W,V⟩
  rcases H with h|h|h|h|h|h|h|h|h
  · refine ⟨0,0,fun t TL TU=>?_⟩
    norm_num [branch,h]
  · refine ⟨1,2,fun t TL TU=>?_⟩
    norm_num [branch,h]
    <;> linarith
  · refine ⟨2,1,fun t TL TU=>?_⟩
    norm_num [branch,h]
    <;> linarith
  · refine ⟨1,0,fun t TL TU=>?_⟩
    norm_num [branch,h];linarith
  · refine ⟨0,1,fun t TL TU=>?_⟩
    norm_num [branch,h];linarith
  · refine ⟨1,1,fun t TL TU=>?_⟩
    norm_num [branch,h];linarith
  · refine ⟨2,0,fun t TL TU=>?_⟩
    norm_num [branch,h];linarith
  · refine ⟨0,2,fun t TL TU=>?_⟩
    norm_num [branch,h];linarith
  · refine ⟨2,2,fun t TL TU=>?_⟩
    norm_num [branch,h];linarith

/-- A coupling table with row/column margins in a state of mass p:
r is mass first signal 1, s is mass second signal 1. -/
def lowerCoupling (p r s:ℝ):=max 0 (r+s-p)
def upperCoupling (r s:ℝ):=min r s
def couplingValid (p r s z:ℝ):Prop :=
  0 ≤ z ∧ 0 ≤ r-z ∧ 0 ≤ s-z ∧ 0 ≤ p-r-s+z

theorem coupling_iff (p r s z:ℝ) :
    couplingValid p r s z ↔ lowerCoupling p r s ≤ z ∧ z ≤ upperCoupling r s := by
  unfold couplingValid lowerCoupling upperCoupling
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨A,B,C,D⟩
    exact ⟨⟨A,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨A,B⟩,C,D⟩
    exact ⟨A,by linarith,by linarith,by linarith⟩

/-- Every point of the difference interval is realizable by two
nonnegative joint tables, each with the announced marginal experiments. -/
theorem difference_interval (l₀ u₀ l₁ u₁ z:ℝ) (H₀:l₀ ≤ u₀) (H₁:l₁ ≤ u₁):
    (∃ v₀ v₁, l₀ ≤ v₀ ∧ v₀ ≤ u₀ ∧ l₁ ≤ v₁ ∧ v₁ ≤ u₁ ∧ v₁-v₀=z) ↔
    l₁-u₀ ≤ z ∧ z ≤ u₁-l₀ := by
  constructor
  · rintro ⟨v₀,v₁,A,B,C,D,rfl⟩
    constructor <;> linarith
  · rintro ⟨A,B⟩
    let v₀:=max l₀ (l₁-z)
    have X:l₀ ≤ v₀:=le_max_left _ _
    have Y:l₁-z ≤ v₀:=le_max_right _ _
    have Z:v₀ ≤ u₀:=max_le H₀ (by linarith)
    have W:v₀ ≤ u₁-z:=max_le (by linarith) (by linarith)
    exact ⟨v₀,v₀+z,X,Z,by linarith,by linarith,by ring⟩

#print axioms pure_robust_saddle
#print axioms coupling_iff
#print axioms difference_interval
end
end DecisionStoppingTiming
