import Mathlib
namespace DecisionStoppingTiming
noncomputable section
def distI (l u x:ℝ) := max 0 (max (l-x) (x-u))
def intervalFloor (l₀ u₀ l₁ u₁ L U:ℝ) :=
  max 0 (max (l₀-u₁) (max (l₁-u₀) (max (l₀-U)
    (max (l₁-U) (max (l₀+l₁-2*U)
      (max (L-u₀) (max (L-u₁) (2*L-u₀-u₁))))))))

/-- Exact minimization of the sum of distances to two intervals over a
third interval. All candidates correspond to policies with a fixed
sign of the adversarial coupling coefficient. -/
theorem distance_sum_min (l₀ u₀ l₁ u₁ L U:ℝ)
    (A:l₀ ≤ u₀) (B:l₁ ≤ u₁) (C:L ≤ U) :
    (∀ z, L ≤ z → z ≤ U → intervalFloor l₀ u₀ l₁ u₁ L U ≤ distI l₀ u₀ z+distI l₁ u₁ z) ∧
    ∃ z, L ≤ z ∧ z ≤ U ∧ distI l₀ u₀ z+distI l₁ u₁ z=intervalFloor l₀ u₀ l₁ u₁ L U := by
  let M:=intervalFloor l₀ u₀ l₁ u₁ L U
  have MB : 0 ≤ M ∧ l₀-u₁ ≤ M ∧ l₁-u₀ ≤ M ∧ l₀-U ≤ M ∧ l₁-U ≤ M ∧
      l₀+l₁-2*U ≤ M ∧ L-u₀ ≤ M ∧ L-u₁ ≤ M ∧ 2*L-u₀-u₁ ≤ M := by
    dsimp [M,intervalFloor]
    repeat' first | constructor | apply le_max_left | apply le_max_of_le_right | exact le_rfl
  have lower(z:ℝ)(H:L ≤ z)(J:z ≤ U):M ≤ distI l₀ u₀ z+distI l₁ u₁ z:=by
    have bounds (l u:ℝ):0 ≤ distI l u z ∧ l-z ≤ distI l u z ∧ z-u ≤ distI l u z:=
      ⟨le_max_left _ _,le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨P,Q,R⟩:=bounds l₀ u₀
    obtain ⟨S,T,V⟩:=bounds l₁ u₁
    dsimp [M,intervalFloor]
    repeat' apply max_le
    all_goals linarith only [H,J,P,Q,R,S,T,V]
  refine ⟨lower,?_⟩
  obtain ⟨M0,M01,M10,M0U,M1U,MMU,ML0,ML1,MLL⟩:=MB
  let z:=max L (max (l₀-M) (max (l₁-M) ((l₀+l₁-M)/2)))
  have ZL:L ≤ z:=le_max_left _ _
  have Z0:l₀-M ≤ z:=le_max_of_le_right (le_max_left _ _)
  have Z1:l₁-M ≤ z:=le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have Z2:(l₀+l₁-M)/2 ≤ z:=le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have ZU:z ≤ U:=by
    dsimp [z]
    repeat' apply max_le
    all_goals linarith only [C,M0U,M1U,MMU]
  have ZR0:z ≤ u₀+M:=by
    dsimp [z]
    repeat' apply max_le
    all_goals linarith only [A,B,M0,M01,M10,ML0,ML1,MLL]
  have ZR1:z ≤ u₁+M:=by
    dsimp [z]
    repeat' apply max_le
    all_goals linarith only [A,B,M0,M01,M10,ML0,ML1,MLL]
  have ZR2:z ≤ (u₀+u₁+M)/2:=by
    dsimp [z]
    repeat' apply max_le
    all_goals linarith only [A,B,M0,M01,M10,ML0,ML1,MLL]
  refine ⟨z,ZL,ZU,le_antisymm ?_ (lower z ZL ZU)⟩
  unfold distI
  rcases le_total (l₀-z) (z-u₀) with H0|H0 <;>
    rcases le_total (l₁-z) (z-u₁) with H1|H1
  · rw [max_eq_right H0,max_eq_right H1]
    rcases le_total 0 (z-u₀) with P|P <;> rcases le_total 0 (z-u₁) with Q|Q
    all_goals first | rw [max_eq_right P,max_eq_right Q] | rw [max_eq_right P,max_eq_left Q] |
      rw [max_eq_left P,max_eq_right Q] | rw [max_eq_left P,max_eq_left Q]
    all_goals linarith only [ZR0,ZR1,ZR2,M0]
  · rw [max_eq_right H0,max_eq_left H1]
    rcases le_total 0 (z-u₀) with P|P <;> rcases le_total 0 (l₁-z) with Q|Q
    all_goals first | rw [max_eq_right P,max_eq_right Q] | rw [max_eq_right P,max_eq_left Q] |
      rw [max_eq_left P,max_eq_right Q] | rw [max_eq_left P,max_eq_left Q]
    all_goals linarith only [ZR0,Z1,M10,M0]
  · rw [max_eq_left H0,max_eq_right H1]
    rcases le_total 0 (l₀-z) with P|P <;> rcases le_total 0 (z-u₁) with Q|Q
    all_goals first | rw [max_eq_right P,max_eq_right Q] | rw [max_eq_right P,max_eq_left Q] |
      rw [max_eq_left P,max_eq_right Q] | rw [max_eq_left P,max_eq_left Q]
    all_goals linarith only [Z0,ZR1,M01,M0]
  · rw [max_eq_left H0,max_eq_left H1]
    rcases le_total 0 (l₀-z) with P|P <;> rcases le_total 0 (l₁-z) with Q|Q
    all_goals first | rw [max_eq_right P,max_eq_right Q] | rw [max_eq_right P,max_eq_left Q] |
      rw [max_eq_left P,max_eq_right Q] | rw [max_eq_left P,max_eq_left Q]
    all_goals linarith only [Z0,Z1,Z2,M0]
#print axioms distance_sum_min

end
end DecisionStoppingTiming
