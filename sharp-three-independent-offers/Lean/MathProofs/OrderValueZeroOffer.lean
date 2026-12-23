import MathProofs.OrderValueCounterexample

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

theorem stop_of_zero_mean {n : ℕ} (X : Law n) (t : ℝ)
    (ht : 0 ≤ t) (hx : mu X = 0) : stop X t = t := by
  apply le_antisymm _ (stop_ge_level X t)
  simpa only [hx, zero_add] using stop_le_mean_plus X t ht

theorem stop_at_zero {n : ℕ} (X : Law n) : stop X 0 = mu X := by
  apply le_antisymm _ (stop_ge_mu X 0)
  simpa only [add_zero] using stop_le_mean_plus X 0 le_rfl

/-- A mean-zero offer cannot create a value of advance order information. -/
theorem zero_offer_no_order_gain {n m k : ℕ}
    (X : Law n) (Y : Law m) (Z : Law k) (hz : mu Z = 0) :
    H3 X Y Z = R3 X Y Z := by
  have hzX : after Z X = mu X := stop_of_zero_mean Z _ (mu_nonneg X) hz
  have hzY : after Z Y = mu Y := stop_of_zero_mean Z _ (mu_nonneg Y) hz
  have hXz : after X Z = mu X := by simpa only [after, hz] using stop_at_zero X
  have hYz : after Y Z = mu Y := by simpa only [after, hz] using stop_at_zero Y
  have ha (A : Law n) (B : Law m) : 0 ≤ after A B :=
    (mu_nonneg A).trans (stop_ge_mu A _)
  have hb : 0 ≤ after Y X := (mu_nonneg Y).trans (stop_ge_mu Y _)
  have hc : 0 ≤ averageAfter X Y := by
    unfold averageAfter
    linarith only [ha X Y, hb]
  unfold H3 R3
  rw [stop_of_zero_mean Z _ hc hz, stop_of_zero_mean Z _ (ha X Y) hz,
    stop_of_zero_mean Z _ hb hz]
  unfold averageAfter
  rw [hYz, hzY, hzX, hXz]
  rw [show (mu Y + mu Y)/2 = mu Y by ring,
    show (mu X + mu X)/2 = mu X by ring]
  unfold after
  ring

/-- One can always ignore the other two offers until the chosen label. -/
theorem hidden_ge_last_mean {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    mu Z ≤ H3 X Y Z := by
  have b (U : Law m) : mu Z ≤ averageAfter U Z := by
    unfold averageAfter after
    linarith only [stop_ge_level U (mu Z), stop_ge_mu Z (mu U)]
  have c : mu Z ≤ averageAfter Z X := by
    unfold averageAfter after
    linarith only [stop_ge_level X (mu Z), stop_ge_mu Z (mu X)]
  unfold H3
  linarith only [(b Y).trans (stop_ge_level X _),
    c.trans (stop_ge_level Y _), stop_ge_mu Z (averageAfter X Y)]

#print axioms zero_offer_no_order_gain
#print axioms hidden_ge_last_mean
end
end OrderValue
