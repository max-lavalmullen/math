import MathProofs.OrderValueEnvelopeBasics

namespace OrderValue
noncomputable section

theorem after_caps {n m : ℕ} (X : Law n) (Y : Law m) :
    after X Y=mu X+mu Y-cap X (mu Y) := by
  unfold after cap
  ring

theorem paired_thresholds {n m : ℕ} (X : Law n) (Y : Law m) :
    min (after X Y) (after Y X) =
      mu X+mu Y-max (cap X (mu Y)) (cap Y (mu X)) ∧
    max (after X Y) (after Y X) =
      mu X+mu Y-min (cap X (mu Y)) (cap Y (mu X)) := by
  rw [after_caps X Y, after_caps Y X, add_comm (mu Y)]
  rcases le_total (cap X (mu Y)) (cap Y (mu X)) with H | H
  · have B := sub_le_sub_left H (mu X+mu Y)
    rw [min_eq_right B,max_eq_left B,max_eq_right H,min_eq_left H]
    exact ⟨rfl,rfl⟩
  · have B := sub_le_sub_left H (mu X+mu Y)
    rw [min_eq_left B,max_eq_right B,max_eq_left H,min_eq_right H]
    exact ⟨rfl,rfl⟩

theorem h3_stops {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    3*H3 X Y Z = stop X (averageAfter Y Z) +
      stop Y (averageAfter X Z) + stop Z (averageAfter X Y) := by
  unfold H3 averageAfter
  rw [add_comm (after Z X) (after X Z)]
  ring

theorem r3_gap_tents {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    12*(R3 X Y Z-H3 X Y Z) =
      tentMean X (min (after Y Z) (after Z Y)) (max (after Y Z) (after Z Y)) +
      tentMean Y (min (after X Z) (after Z X)) (max (after X Z) (after Z X)) +
      tentMean Z (min (after X Y) (after Y X)) (max (after X Y) (after Y X)) := by
  have H {e : ℕ} (A : Law e) (b c : ℝ) :
      tentMean A (min b c) (max b c)=2*(stop A b+stop A c-2*stop A ((b+c)/2)) := by
    unfold tentMean
    rw [min_add_max]
    rcases le_total b c with H | H
    · rw [min_eq_left H, max_eq_right H]
    · rw [min_eq_right H, max_eq_left H, add_comm (stop A b)]
  rw [H,H,H]
  unfold R3 H3 averageAfter
  ring

#print axioms after_caps
#print axioms paired_thresholds
#print axioms h3_stops
#print axioms r3_gap_tents
end
end OrderValue
