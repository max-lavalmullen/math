import MathProofs.WassersteinEVIMeshComparison
import MathProofs.WassersteinEVIDiscreteWindow

/-! Quantitative stability of different time meshes with different
starting points. This is strong enough for contraction and the
semigroup law of the limiting minimizing movements. -/
open Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem sqrt_weighted_comparison {h k A B C : ℝ}
    (h0 : 0 ≤ h) (k0 : 0 ≤ k) (a0 : 0 ≤ A) (b0 : 0 ≤ B) (c0 : 0 ≤ C)
    (eq : k*A+h*B ≤ (h+k)*C) :
    k*√A+h*√B ≤ (h+k)*√C := by
  have l : 0 ≤ k*√A+h*√B := add_nonneg (mul_nonneg k0 (Real.sqrt_nonneg _)) (mul_nonneg h0 (Real.sqrt_nonneg _))
  have r : 0 ≤ (h+k)*√C := mul_nonneg (add_nonneg h0 k0) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ l r).mp
  calc
    _ ≤ (h+k)*(k*(√A)^2+h*(√B)^2) := by
      nlinarith only [mul_nonneg (mul_nonneg h0 k0) (sq_nonneg (√A-√B))]
    _ ≤ ((h+k)*√C)^2 := by
      rw [mul_pow,Real.sq_sqrt a0,Real.sq_sqrt b0,Real.sq_sqrt c0]
      nlinarith only [mul_le_mul_of_nonneg_left eq (add_nonneg h0 k0)]

def meshDistanceMajorant (D R V : ℝ) : ℝ := D^2+2*D*√R*√(√V)+R*√V

theorem meshDistanceMajorant_eq_square {D R V : ℝ} (R0 : 0 ≤ R) :
    meshDistanceMajorant D R V = (D+√R*√(√V))^2 := by
  unfold meshDistanceMajorant
  rw [add_sq,mul_pow,Real.sq_sqrt R0,Real.sq_sqrt (Real.sqrt_nonneg V)]
  ring

theorem meshDistanceMajorant_recur {h k D R : ℝ} (hp : 0 ≤ h) (kp : 0 ≤ k)
    (d0 : 0 ≤ D) (r0 : 0 ≤ R) (i j : ℕ) :
    k*meshDistanceMajorant D R (entropyMeshVariance h k i (j+1))+
    h*meshDistanceMajorant D R (entropyMeshVariance h k (i+1) j) ≤
      (h+k)*meshDistanceMajorant D R (entropyMeshVariance h k (i+1) (j+1)) := by
  have S := entropyMeshVariance_sqrt_recur hp kp i j
  have T := sqrt_weighted_comparison hp kp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) S
  have e := mul_le_mul_of_nonneg_left S r0
  have ff := mul_le_mul_of_nonneg_left T (show 0 ≤ 2*D*√R by positivity)
  unfold meshDistanceMajorant
  nlinarith only [e,ff]

theorem entropy_resolvent_unequal_start_mesh_bound {E : X → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {h k : ℝ} (hp : 0 < h) (kp : 0 < k) {R : ℝ} (R0 : 0 ≤ R)
    (spread : ∀ x y, E x-E y ≤ R) (x y : ℕ → X)
    (sx : ∀ i, IsEntropyResolvent E h (x i) (x (i+1)))
    (sy : ∀ j, IsEntropyResolvent E k (y j) (y (j+1))) (i j : ℕ) :
    dist (x i) (y j)^2 ≤ meshDistanceMajorant (dist (x 0) (y 0)) R (entropyMeshVariance h k i j) := by
  let D := dist (x 0) (y 0)
  have d0 : 0 ≤ D := dist_nonneg
  have aux (z : ℕ → X) (w : X) {a : ℝ} (ap : 0 < a) (N : ℕ) (V : ℝ)
      (st : ∀ j, IsEntropyResolvent E a (z j) (z (j+1)))
      (bound : (N:ℝ)*a ≤ √V) :
      dist (z N) w ^ 2 ≤ meshDistanceMajorant (dist (z 0) w) R V := by
    have H := entropy_resolvent_window_squared_distance gc ap z st 0 N
    simp only [zero_add] at H
    have A := (mul_le_mul_of_nonneg_left (spread (z 0) (z N)) (show 0 ≤ (N:ℝ)*a by positivity))
    have L : dist (z N) (z 0)^2 ≤ R*√V := by
      rw [dist_comm]
      exact (H.trans A).trans (by rw [mul_comm _ R];exact mul_le_mul_of_nonneg_left bound R0)
    have L' : dist (z N) (z 0) ≤ √R*√(√V) := by
      apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      rwa [mul_pow,Real.sq_sqrt R0,Real.sq_sqrt (Real.sqrt_nonneg V)]
    rw [meshDistanceMajorant_eq_square R0]
    exact pow_le_pow_left₀ dist_nonneg ((dist_triangle _ (z 0) _).trans (by linarith only [L'])) _
  have xB (i : ℕ) : (i:ℝ)*h ≤ √(entropyMeshVariance h k i 0) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (entropyMeshVariance_nonneg hp.le kp.le _ _)]
    have hn : 0 ≤ (h+k)*((i:ℝ)*h)/2 := by positivity
    simpa [entropyMeshVariance] using le_add_of_nonneg_right (a:=((i:ℝ)*h)^2) hn
  have yB (j : ℕ) : (j:ℝ)*k ≤ √(entropyMeshVariance h k 0 j) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (entropyMeshVariance_nonneg hp.le kp.le _ _)]
    have hn : 0 ≤ (h+k)*((j:ℝ)*k)/2 := by positivity
    simpa [entropyMeshVariance] using le_add_of_nonneg_right (a:=((j:ℝ)*k)^2) hn
  induction i generalizing j with
  | zero =>
    rw [dist_comm (x 0) (y j),dist_comm (x 0) (y 0)]
    exact aux y (x 0) kp j _ sy (yB j)
  | succ i ih =>
    induction j with
    | zero => exact aux x (y 0) hp (i+1) _ sx (xB (i+1))
    | succ j jh =>
      apply le_of_mul_le_mul_left _ (show 0 < h+k by positivity)
      have H := entropy_resolvent_cross_step gc hp kp (sx i) (sy j)
      have A := mul_le_mul_of_nonneg_left (ih (j+1)) kp.le
      have B := mul_le_mul_of_nonneg_left jh hp.le
      have C := meshDistanceMajorant_recur hp.le kp.le d0 R0 i j
      nlinarith only [H,A,B,C]

theorem entropy_resolvent_equal_time_limit_stability {E : X → ℝ}
    (gc : HasCommonBaseSquaredConvexity E) {R : ℝ} (R0 : 0 ≤ R)
    (spread : ∀ x y, E x-E y ≤ R) {h k : ℕ → ℝ}
    (hp : ∀ n, 0 < h n) (kp : ∀ n, 0 < k n)
    (hl : Tendsto h atTop (𝓝 0)) (kl : Tendsto k atTop (𝓝 0))
    (x y : ℕ → ℕ → X) (sx : ∀ n i, IsEntropyResolvent E (h n) (x n i) (x n (i+1)))
    (sy : ∀ n j, IsEntropyResolvent E (k n) (y n j) (y n (j+1)))
    {D : ℝ} (D0 : 0 ≤ D) (dl : Tendsto (fun n ↦ dist (x n 0) (y n 0)) atTop (𝓝 D))
    (I J : ℕ → ℕ) {t : ℝ}
    (il : Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 t))
    (jl : Tendsto (fun n ↦ (J n:ℝ)*k n) atTop (𝓝 t))
    {u v : X} (ux : Tendsto (fun n ↦ x n (I n)) atTop (𝓝 u))
    (vy : Tendsto (fun n ↦ y n (J n)) atTop (𝓝 v)) :
    dist u v ≤ D := by
  let V (n : ℕ) := entropyMeshVariance (h n) (k n) (I n) (J n)
  have vl : Tendsto V atTop (𝓝 0) := by
    simpa [V,entropyMeshVariance] using
      ((il.sub jl).pow 2).add (((hl.add kl).mul (il.add jl)).div_const 2)
  have con : Continuous (fun z : ℝ×ℝ ↦ meshDistanceMajorant z.1 R z.2) := by
    unfold meshDistanceMajorant
    exact ((continuous_fst.pow 2).add
      ((((continuous_const.mul continuous_fst).mul continuous_const).mul
        (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp continuous_snd))))).add
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_snd))
  have Ml : Tendsto (fun n ↦ meshDistanceMajorant (dist (x n 0) (y n 0)) R (V n))
      atTop (𝓝 (D^2)) := by
    have H := con.continuousAt.tendsto.comp (dl.prodMk_nhds vl)
    simpa only [meshDistanceMajorant,Real.sqrt_zero,mul_zero,add_zero,Function.comp_apply] using H
  have H := le_of_tendsto_of_tendsto' ((ux.dist vy).pow 2) Ml (fun n ↦
    entropy_resolvent_unequal_start_mesh_bound gc (hp n) (kp n) R0 spread _ _ (sx n) (sy n) (I n) (J n))
  exact (sq_le_sq₀ dist_nonneg D0).mp H

#print axioms sqrt_weighted_comparison
#print axioms meshDistanceMajorant_recur
#print axioms entropy_resolvent_unequal_start_mesh_bound
#print axioms entropy_resolvent_equal_time_limit_stability
end
end WassersteinHarmonicMapUniqueness
