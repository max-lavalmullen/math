import MathProofs.WassersteinEVIResolvent

/-! Exact telescoping discrete EVI on arbitrary windows of a resolvent
chain. The nonnegative kinetic remainder is retained. The next step
is to identify the sums with interval integrals and pass to their limit. -/
open Set Filter
open scoped BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem entropy_resolvent_chain_energy_antitone {E : X → ℝ} {h : ℝ} (hp : 0 < h)
    (x : ℕ → X) (step : ∀ i, IsEntropyResolvent E h (x i) (x (i+1))) :
    Antitone (E ∘ x) := by
  apply antitone_nat_of_succ_le
  intro i
  have L := step i (x i)
  rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] at L
  exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))).trans L

theorem entropy_resolvent_window_evi {E : X → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {h : ℝ} (hp : 0 < h) (x : ℕ → X) (step : ∀ i, IsEntropyResolvent E h (x i) (x (i+1)))
    (y : X) (m n : ℕ) :
    dist (x (m+n)) y ^ 2 / 2 +
      h*(∑ k ∈ Finset.range n, (E (x (m+k+1))-E y)) +
      (∑ k ∈ Finset.range n, dist (x (m+k)) (x (m+k+1))^2 / 2) ≤
    dist (x m) y ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have B := entropy_resolvent_discrete_evi gc hp (step (m+n)) y
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_succ]
    linarith only [B,ih]

theorem entropy_resolvent_window_action {E : X → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {h : ℝ} (hp : 0 < h) (x : ℕ → X) (step : ∀ i, IsEntropyResolvent E h (x i) (x (i+1)))
    (m n : ℕ) :
    (∑ k ∈ Finset.range n, dist (x (m+k)) (x (m+k+1))^2) ≤
      h*(E (x m)-E (x (m+n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have B := entropy_resolvent_discrete_evi gc hp (step (m+n)) (x (m+n))
    rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,
      dist_comm (x (m+n+1)) (x (m+n))] at B
    simp only [Finset.sum_range_succ,Nat.add_assoc]
    simpa only [Nat.add_assoc] using
      (show (∑ k ∈ Finset.range n, dist (x (m+k)) (x (m+k+1))^2) +
        dist (x (m+n)) (x (m+n+1))^2 ≤ h*(E (x m)-E (x (m+n+1))) by
          linarith only [B,ih])

theorem entropy_resolvent_window_squared_distance {E : X → ℝ}
    (gc : HasCommonBaseSquaredConvexity E) {h : ℝ} (hp : 0 < h)
    (x : ℕ → X) (step : ∀ i, IsEntropyResolvent E h (x i) (x (i+1))) (m n : ℕ) :
    dist (x m) (x (m+n))^2 ≤ ((n:ℝ)*h)*(E (x m)-E (x (m+n))) := by
  have dist_sum : dist (x m) (x (m+n)) ≤ ∑ k ∈ Finset.range n,dist (x (m+k)) (x (m+k+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.add_succ]
      exact (dist_triangle _ (x (m+n)) _).trans (add_le_add_right ih _)
  have card : (∑ k ∈ Finset.range n, (1:ℝ)^2) = n := by simp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun k ↦ (1:ℝ)) (fun k ↦ dist (x (m+k)) (x (m+k+1)))
  simp only [one_mul,card] at cs
  have E := entropy_resolvent_window_action gc hp x step m n
  calc
    _ ≤ (∑ k ∈ Finset.range n, dist (x (m+k)) (x (m+k+1)))^2 :=
      pow_le_pow_left₀ dist_nonneg dist_sum _
    _ ≤ _ := cs.trans (by convert mul_le_mul_of_nonneg_left E (Nat.cast_nonneg n) using 1 <;> ring)

#print axioms entropy_resolvent_chain_energy_antitone
#print axioms entropy_resolvent_window_evi
#print axioms entropy_resolvent_window_action
#print axioms entropy_resolvent_window_squared_distance
end
end WassersteinHarmonicMapUniqueness
