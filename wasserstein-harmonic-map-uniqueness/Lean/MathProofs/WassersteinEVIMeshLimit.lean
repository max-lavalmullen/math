import MathProofs.WassersteinEVIMeshComparison

/-! Mesh-independent pointwise limits at a prescribed real time. This
does not yet establish the integrated evolution variational inequality
or that the resulting family is a semigroup. -/
open Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MetricSpace Y]

theorem entropy_resolvent_cauchy_at_approximate_time {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {R : ℝ} (R0 : 0 ≤ R) (spread : ∀ x y, E x-E y ≤ R)
    (a : Y) {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hL : Tendsto h atTop (𝓝 0))
    (x : ℕ → ℕ → Y) (ini : ∀ n, x n 0 = a)
    (step : ∀ n i, IsEntropyResolvent E (h n) (x n i) (x n (i+1)))
    (I : ℕ → ℕ) {t : ℝ} (tL : Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 t)) :
    CauchySeq (fun n ↦ x n (I n)) := by
  let fst : ℕ × ℕ → ℕ := Prod.fst
  let snd : ℕ × ℕ → ℕ := Prod.snd
  have F : Tendsto fst atTop atTop := by
    exact tendsto_atTop.mpr (fun a ↦ eventually_atTop.mpr ⟨(a,0),fun _ hb ↦ hb.1⟩)
  have G : Tendsto snd atTop atTop := by
    exact tendsto_atTop.mpr (fun a ↦ eventually_atTop.mpr ⟨(0,a),fun _ hb ↦ hb.2⟩)
  have vL : Tendsto (fun n : ℕ × ℕ ↦ entropyMeshVariance (h n.1) (h n.2) (I n.1) (I n.2))
      atTop (𝓝 0) := by
    have aL := tL.comp F
    have bL := tL.comp G
    have hh := (hL.comp F).add (hL.comp G)
    have LL := ((aL.sub bL).pow 2).add ((hh.mul (aL.add bL)).div_const 2)
    simpa [entropyMeshVariance,Function.comp_def,fst,snd] using LL
  have U : Tendsto (fun n : ℕ × ℕ ↦ 2*R*√(entropyMeshVariance (h n.1) (h n.2) (I n.1) (I n.2)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using
      ((continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.comp vL :
        Tendsto ((fun u : ℝ ↦ 2*R*√u) ∘ (fun n : ℕ × ℕ ↦ entropyMeshVariance (h n.1) (h n.2) (I n.1) (I n.2)))
          atTop (𝓝 (2*R*√(0:ℝ))))
  have UP (n : ℕ × ℕ) : dist (x n.1 (I n.1)) (x n.2 (I n.2)) ^ 2 ≤
      2*R*√(entropyMeshVariance (h n.1) (h n.2) (I n.1) (I n.2)) :=
    entropy_resolvent_unequal_mesh_bound gc (hp _) (hp _) R0 spread _ _
      ((ini _).trans (ini _).symm) (step _) (step _) _ _
  have sq : Tendsto (fun n : ℕ × ℕ ↦ dist (x n.1 (I n.1)) (x n.2 (I n.2)) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds U (fun _ ↦ sq_nonneg _) UP
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have lim := Real.continuous_sqrt.continuousAt.tendsto.comp sq
  change Tendsto (fun n : ℕ × ℕ ↦ √(dist (x n.1 (I n.1)) (x n.2 (I n.2)) ^ 2))
    atTop (𝓝 (√(0:ℝ))) at lim
  simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using lim

theorem entropy_resolvent_time_limit_exists [CompleteSpace Y]
    {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {R : ℝ} (R0 : 0 ≤ R) (spread : ∀ x y, E x-E y ≤ R)
    (a : Y) {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hL : Tendsto h atTop (𝓝 0))
    (x : ℕ → ℕ → Y) (ini : ∀ n, x n 0 = a)
    (step : ∀ n i, IsEntropyResolvent E (h n) (x n i) (x n (i+1)))
    (I : ℕ → ℕ) {t : ℝ} (tL : Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 t)) :
    ∃ w : Y, Tendsto (fun n ↦ x n (I n)) atTop (𝓝 w) :=
  cauchySeq_tendsto_of_complete (entropy_resolvent_cauchy_at_approximate_time gc R0 spread a hp hL x ini step I tL)

/-- Two vanishing step schedules starting at the same point give the same
Hölder bound between limiting times as a single schedule. -/
theorem entropy_resolvent_time_limit_bound
    {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {R : ℝ} (R0 : 0 ≤ R) (spread : ∀ x y, E x-E y ≤ R)
    {h k : ℕ → ℝ} (hp : ∀ n, 0 < h n) (kp : ∀ n, 0 < k n)
    (hL : Tendsto h atTop (𝓝 0)) (kL : Tendsto k atTop (𝓝 0))
    (x y : ℕ → ℕ → Y) (ini : ∀ n, x n 0 = y n 0)
    (sx : ∀ n i, IsEntropyResolvent E (h n) (x n i) (x n (i+1)))
    (sy : ∀ n j, IsEntropyResolvent E (k n) (y n j) (y n (j+1)))
    (I J : ℕ → ℕ) {t s : ℝ}
    (tL : Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 t))
    (sL : Tendsto (fun n ↦ (J n:ℝ)*k n) atTop (𝓝 s))
    {u v : Y} (ux : Tendsto (fun n ↦ x n (I n)) atTop (𝓝 u))
    (vy : Tendsto (fun n ↦ y n (J n)) atTop (𝓝 v)) : dist u v ^ 2 ≤ 2*R*|t-s| := by
  have upper : ∀ n, dist (x n (I n)) (y n (J n)) ^ 2 ≤
      2*R*√(entropyMeshVariance (h n) (k n) (I n) (J n)) :=
    fun n ↦ entropy_resolvent_unequal_mesh_bound gc (hp n) (kp n) R0 spread _ _
      (ini n) (sx n) (sy n) (I n) (J n)
  have lvar : Tendsto (fun n ↦ entropyMeshVariance (h n) (k n) (I n) (J n)) atTop (𝓝 ((t-s)^2)) := by
    simpa [entropyMeshVariance] using
      ((tL.sub sL).pow 2).add (((hL.add kL).mul (tL.add sL)).div_const 2)
  have lim : Tendsto (fun n ↦ 2*R*√(entropyMeshVariance (h n) (k n) (I n) (J n))) atTop
      (𝓝 (2*R*|t-s|)) := by
    simpa only [Real.sqrt_sq_eq_abs,Function.comp_apply] using
      ((continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.comp lvar :
        Tendsto ((fun z : ℝ ↦ 2*R*√z) ∘ (fun n ↦ entropyMeshVariance (h n) (k n) (I n) (J n)))
          atTop (𝓝 (2*R*√((t-s)^2))))
  exact le_of_tendsto_of_tendsto' ((ux.dist vy).pow 2) lim upper

/-- Mesh independence at equal times is the zero right-hand-side case. -/
theorem entropy_resolvent_time_limit_unique_among_meshes
    {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {R : ℝ} (R0 : 0 ≤ R) (spread : ∀ x y, E x-E y ≤ R)
    {h k : ℕ → ℝ} (hp : ∀ n, 0 < h n) (kp : ∀ n, 0 < k n)
    (hL : Tendsto h atTop (𝓝 0)) (kL : Tendsto k atTop (𝓝 0))
    (x y : ℕ → ℕ → Y) (ini : ∀ n, x n 0 = y n 0)
    (sx : ∀ n i, IsEntropyResolvent E (h n) (x n i) (x n (i+1)))
    (sy : ∀ n j, IsEntropyResolvent E (k n) (y n j) (y n (j+1)))
    (I J : ℕ → ℕ) {t : ℝ}
    (tL : Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 t))
    (sL : Tendsto (fun n ↦ (J n:ℝ)*k n) atTop (𝓝 t))
    {u v : Y} (ux : Tendsto (fun n ↦ x n (I n)) atTop (𝓝 u))
    (vy : Tendsto (fun n ↦ y n (J n)) atTop (𝓝 v)) : u = v := by
  have B := entropy_resolvent_time_limit_bound gc R0 spread hp kp hL kL x y ini sx sy I J tL sL ux vy
  have Z : dist u v ^ 2 ≤ 0 := by simpa only [sub_self,abs_zero,mul_zero] using B
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm Z (sq_nonneg _)))

#print axioms entropy_resolvent_cauchy_at_approximate_time
#print axioms entropy_resolvent_time_limit_exists
#print axioms entropy_resolvent_time_limit_bound
#print axioms entropy_resolvent_time_limit_unique_among_meshes
end
end WassersteinHarmonicMapUniqueness
