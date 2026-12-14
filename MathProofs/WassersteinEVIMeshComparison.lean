import MathProofs.WassersteinEVIResolvent

/-! A quantitative comparison of two unequal resolvent time meshes.
Squared times satisfy an exact discrete martingale identity; a square-root
bound follows from the concavity needed for the cross-step EVI inequality. -/
open Set Filter
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MetricSpace Y]

def entropyMeshVariance (h k : ℝ) (i j : ℕ) : ℝ :=
  ((i:ℝ)*h-(j:ℝ)*k)^2 + (h+k)*((i:ℝ)*h+(j:ℝ)*k)/2

theorem entropyMeshVariance_nonneg {h k : ℝ} (h0 : 0 ≤ h) (k0 : 0 ≤ k) (i j : ℕ) :
    0 ≤ entropyMeshVariance h k i j := by
  unfold entropyMeshVariance
  positivity

theorem entropyMeshVariance_recur (h k : ℝ) (i j : ℕ) :
    k*entropyMeshVariance h k i (j+1) + h*entropyMeshVariance h k (i+1) j =
      (h+k)*entropyMeshVariance h k (i+1) (j+1) := by
  unfold entropyMeshVariance
  push_cast
  ring

theorem entropyMeshVariance_sqrt_recur {h k : ℝ} (h0 : 0 ≤ h) (k0 : 0 ≤ k) (i j : ℕ) :
    k*√(entropyMeshVariance h k i (j+1)) + h*√(entropyMeshVariance h k (i+1) j) ≤
      (h+k)*√(entropyMeshVariance h k (i+1) (j+1)) := by
  let a := √(entropyMeshVariance h k i (j+1))
  let b := √(entropyMeshVariance h k (i+1) j)
  let c := √(entropyMeshVariance h k (i+1) (j+1))
  have ab : 0 ≤ k*a+h*b := by dsimp [a,b]; positivity
  have cb : 0 ≤ (h+k)*c := by dsimp [c]; positivity
  have qa : a^2 = entropyMeshVariance h k i (j+1) := Real.sq_sqrt (entropyMeshVariance_nonneg h0 k0 _ _)
  have qb : b^2 = entropyMeshVariance h k (i+1) j := Real.sq_sqrt (entropyMeshVariance_nonneg h0 k0 _ _)
  have qc : c^2 = entropyMeshVariance h k (i+1) (j+1) := Real.sq_sqrt (entropyMeshVariance_nonneg h0 k0 _ _)
  apply (sq_le_sq₀ ab cb).mp
  calc
    _ ≤ (h+k)*(k*a^2+h*b^2) := by nlinarith only [mul_nonneg (mul_nonneg h0 k0) (sq_nonneg (a-b))]
    _ = ((h+k)*c)^2 := by rw [qa,qb,entropyMeshVariance_recur, mul_pow,qc]; ring

theorem entropy_resolvent_chain_start_bound {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {h : ℝ} (hp : 0 < h) {R : ℝ} (spread : ∀ x y, E x-E y ≤ R)
    (x : ℕ → Y) (step : ∀ i, IsEntropyResolvent E h (x i) (x (i+1))) (n : ℕ) :
    dist (x n) (x 0)^2 ≤ 2*R*((n:ℝ)*h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have en := entropy_resolvent_discrete_evi gc hp (step n) (x 0)
    have H := mul_le_mul_of_nonneg_left (spread (x 0) (x (n+1))) (show 0 ≤ 2*h by positivity)
    push_cast
    nlinarith only [en,H,ih,sq_nonneg (dist (x n) (x (n+1)))]

/-- The squared distance is (O(sqrt{h+k})) at a common fixed time. -/
theorem entropy_resolvent_unequal_mesh_bound {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {h k : ℝ} (hp : 0 < h) (kp : 0 < k) {R : ℝ} (R0 : 0 ≤ R)
    (spread : ∀ x y, E x-E y ≤ R) (x y : ℕ → Y) (ini : x 0 = y 0)
    (sx : ∀ i, IsEntropyResolvent E h (x i) (x (i+1)))
    (sy : ∀ j, IsEntropyResolvent E k (y j) (y (j+1))) (i j : ℕ) :
    dist (x i) (y j)^2 ≤ 2*R*√(entropyMeshVariance h k i j) := by
  have hR : 0 ≤ 2*R := by positivity
  have xbound (i : ℕ) : (i:ℝ)*h ≤ √(entropyMeshVariance h k i 0) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (entropyMeshVariance_nonneg hp.le kp.le _ _)]
    have hn : 0 ≤ (h+k)*((i:ℝ)*h)/2 := by positivity
    simpa [entropyMeshVariance] using le_add_of_nonneg_right (a:=((i:ℝ)*h)^2) hn
  have ybound (j : ℕ) : (j:ℝ)*k ≤ √(entropyMeshVariance h k 0 j) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (entropyMeshVariance_nonneg hp.le kp.le _ _)]
    have hn : 0 ≤ (h+k)*((j:ℝ)*k)/2 := by positivity
    simpa [entropyMeshVariance] using le_add_of_nonneg_right (a:=((j:ℝ)*k)^2) hn
  induction i generalizing j with
  | zero =>
    rw [ini,dist_comm]
    exact (entropy_resolvent_chain_start_bound gc kp spread y sy j).trans
      (mul_le_mul_of_nonneg_left (ybound j) hR)
  | succ i ih =>
    induction j with
    | zero =>
      rw [← ini]
      exact (entropy_resolvent_chain_start_bound gc hp spread x sx (i+1)).trans
        (mul_le_mul_of_nonneg_left (xbound (i+1)) hR)
    | succ j jh =>
      apply le_of_mul_le_mul_left _ (show 0 < h+k by positivity)
      have H := entropy_resolvent_cross_step gc hp kp (sx i) (sy j)
      have A := mul_le_mul_of_nonneg_left (ih (j+1)) kp.le
      have B := mul_le_mul_of_nonneg_left jh hp.le
      have C := mul_le_mul_of_nonneg_left (entropyMeshVariance_sqrt_recur hp.le kp.le i j) hR
      nlinarith only [H,A,B,C]

#print axioms entropyMeshVariance_nonneg
#print axioms entropyMeshVariance_recur
#print axioms entropyMeshVariance_sqrt_recur
#print axioms entropy_resolvent_chain_start_bound
#print axioms entropy_resolvent_unequal_mesh_bound
end
end WassersteinHarmonicMapUniqueness
