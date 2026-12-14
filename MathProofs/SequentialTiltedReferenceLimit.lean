import MathProofs.SequentialLocalLikelihoodLimits

/-! The shifted local finite count experiment converges to its specified
Gaussian experiment for continuous test functions of exponential growth. -/
open scoped BigOperators Topology ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Finset Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem exp_difference_le {M x y : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x-Real.exp y| ≤ Real.exp M * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Iic M).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ Real.differentiableAt_exp)
      (fun z hz ↦ by
        rw [Real.deriv_exp,Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr hz)
      (show y ∈ Iic M from hy) (show x ∈ Iic M from hx)

theorem tilted_fairLaw_limit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {p q : ℕ → ℝ} {p₀ q₀ : ℝ} (hp : Tendsto p atTop (𝓝 p₀)) (hq : Tendsto q atTop (𝓝 q₀))
    {f : ℝ → ℝ} (hf : Continuous f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ z, |f z| ≤ B*Real.exp (A* |z|)) :
    Tendsto (fun n ↦ ∫ z, Real.exp (p n+q n*z)*f z ∂fairLaw (N n)) atTop
      (𝓝 (∫ z, Real.exp (p₀+q₀*z)*f z ∂gaussianReal 0 1)) := by
  let P := |p₀|+1
  let Q := |q₀|+1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hpb : ∀ᶠ n in atTop, p n ≤ P := by
    filter_upwards [Metric.tendsto_nhds.mp hp 1 zero_lt_one] with n hn
    rw [Real.dist_eq] at hn
    dsimp [P]
    linarith [(abs_lt.mp hn).2,le_abs_self p₀]
  have hqb : ∀ᶠ n in atTop, |q n| ≤ Q := by
    filter_upwards [Metric.tendsto_nhds.mp hq 1 zero_lt_one] with n hn
    rw [Real.dist_eq] at hn
    dsimp [Q]
    have H := abs_add_le (q n-q₀) q₀
    rw [sub_add_cancel] at H
    linarith
  have henv {u v : ℝ} (hu : u ≤ P) (hv : |v| ≤ Q) (z : ℝ) :
      |Real.exp (u+v*z)*f z| ≤ (B*Real.exp P) * Real.exp ((A+Q)* |z|) := by
    have hvz : v*z ≤ Q* |z| := calc
      _ ≤ |v*z| := le_abs_self _
      _ = |v| * |z| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (abs_nonneg _)
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (u+v*z)*(B*Real.exp (A* |z|)) :=
        mul_le_mul_of_nonneg_left (hF z) (Real.exp_nonneg _)
      _ ≤ Real.exp (P+Q* |z|)*(B*Real.exp (A* |z|)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by
        rw [show (A+Q) * |z| = Q * |z| + A * |z| by ring]
        rw [Real.exp_add P (Q * |z|), Real.exp_add (Q * |z|) (A * |z|)]
        ring
  have hps : p₀ ≤ P := by dsimp [P]; linarith [le_abs_self p₀]
  have hqs : |q₀| ≤ Q := by dsimp [Q]; linarith
  apply fairLaw_integral_moving_expGrowth hN (by fun_prop)
    (fun n ↦ by fun_prop) (show 0 ≤ A+Q by positivity)
    (show 0 ≤ B*Real.exp P by positivity) (henv hps hqs)
  · filter_upwards [hpb,hqb] with n pn qn
    exact henv pn qn
  · intro R ε hε
    let M := P+Q* |R|
    let D := B*Real.exp (A* |R|)
    let K := Real.exp M
    have hKM : 0 ≤ K := Real.exp_nonneg _
    have hD : 0 ≤ D := by dsimp [D]; positivity
    let δ := ε/(K*D*(1+|R|)+1)
    have hd : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [hpb,hqb,Metric.tendsto_nhds.mp hp δ hd,Metric.tendsto_nhds.mp hq δ hd]
      with n pn qn hpδ hqδ
    intro z hz
    have hz' : |z| ≤ |R| := hz.trans (le_abs_self R)
    have hM {u v : ℝ} (hu : u ≤ P) (hv : |v| ≤ Q) : u+v*z ≤ M := by
      have H : v*z ≤ Q * |R| := (le_abs_self (v*z)).trans (by
        rw [abs_mul]
        exact mul_le_mul hv hz' (abs_nonneg _) hQ)
      dsimp [M]
      linarith
    rw [Real.dist_eq] at hpδ hqδ
    have hdist : |(p n+q n*z)-(p₀+q₀*z)| ≤ δ*(1+|R|) := by
      rw [show p n+q n*z-(p₀+q₀*z) = (p n-p₀)+(q n-q₀)*z by ring]
      calc
        _ ≤ |p n-p₀|+|(q n-q₀)*z| := abs_add_le _ _
        _ ≤ δ + δ* |R| := by
          rw [abs_mul]
          exact add_le_add hpδ.le (mul_le_mul hqδ.le hz' (abs_nonneg _) hd.le)
        _ = _ := by ring
    have hFz : |f z| ≤ D :=
      (hF z).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz' hA)) hB)
    have he := exp_difference_le (hM pn qn) (hM hps hqs)
    rw [show Real.exp (p n+q n*z)*f z - Real.exp (p₀+q₀*z)*f z =
      (Real.exp (p n+q n*z)-Real.exp (p₀+q₀*z))*f z by ring,abs_mul]
    calc
      _ ≤ (K*(δ*(1+|R|)))*D := mul_le_mul
        (he.trans (mul_le_mul_of_nonneg_left hdist hKM)) hFz (abs_nonneg _) (by positivity)
      _ = δ*(K*D*(1+|R|)) := by ring
      _ ≤ ε := by
        have HH : δ * (K*D*(1+|R|)+1) = ε := by
          dsimp [δ]
          exact div_mul_cancel₀ _ (by positivity)
        linarith [HH,hd.le]

theorem gaussian_shift_density (m z : ℝ) :
    gaussianPDFReal m 1 z = gaussianPDFReal 0 1 z * Real.exp (-(m^2)/2+m*z) := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem gaussian_shift_test (m : ℝ) (f : ℝ → ℝ) :
    (∫ z, Real.exp (-(m^2)/2+m*z)*f z ∂gaussianReal 0 1) =
      ∫ z, f z ∂gaussianReal m 1 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    change gaussianPDFReal 0 1 z * (Real.exp (-(m^2)/2+m*z)*f z) = gaussianPDFReal m 1 z * f z
    rw [gaussian_shift_density m z,mul_assoc]

theorem local_countGaussian_test_limit {a : ℕ → ℝ} {a₀ : ℝ} {t : ℕ → ℕ} {s : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (ht : Tendsto t atTop atTop)
    (hs : Tendsto (fun T ↦ (t T : ℝ)/(T:ℝ)) atTop (𝓝 s)) (state : Bool)
    {f : ℝ → ℝ} (hf : Continuous f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ z, |f z| ≤ B*Real.exp (A* |z|)) :
    Tendsto (fun T ↦ ∑ k ∈ range (t T+1),
      countLikelihood (localAccuracy T (a T)) (t T) k state * f (normalizedCount (t T) k))
      atTop (𝓝 (∫ z, f z ∂gaussianReal ((if state then 1 else -1)*a₀*Real.sqrt s) 1)) := by
  let c : ℝ := if state then 1 else -1
  let m := c*a₀*Real.sqrt s
  have hs0 : 0 ≤ s := ge_of_tendsto hs (Eventually.of_forall (fun T ↦ by positivity))
  have hc : c^2 = 1 := by cases state <;> norm_num [c]
  have hM : -(m^2)/2 = -(a₀^2*s)/2 := by
    dsimp [m]
    rw [mul_pow,mul_pow,hc,Real.sq_sqrt hs0]
    ring
  have hp := localLogBaseline_tendsto ha hs
  have hq := (localLogTilt_tendsto ha hs).const_mul c
  have H := tilted_fairLaw_limit ht hp hq hf hA hB hF
  change Tendsto _ atTop (𝓝 (∫ z, Real.exp (-(a₀^2*s)/2+(c*(a₀*Real.sqrt s))*z)*f z ∂gaussianReal 0 1)) at H
  have h0 : c*(a₀*Real.sqrt s) = m := by dsimp [m]; ring
  rw [← hM,h0,gaussian_shift_test] at H
  refine H.congr' ?_
  have hpT : ∀ᶠ T in atTop, 0 < t T := ht.eventually (eventually_gt_atTop 0)
  have hl := Metric.tendsto_nhds.mp (localAccuracy_tendsto_zero ha) 1 zero_lt_one
  filter_upwards [hpT,hl] with T hT hlT
  rw [Real.dist_eq,sub_zero] at hlT
  rw [fairLaw_integral_real]
  apply sum_congr rfl
  intro k hk
  have hkt := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [countLikelihood_eq_fair_mul_relative _ _ _ _ hkt,relativeCount_local_affine hT hkt hlT]
  change fairCount (t T) k * (Real.exp (localLogBaseline T (t T) (a T) +
    c*localLogTilt T (t T) (a T)*normalizedCount (t T) k)*f (normalizedCount (t T) k)) = _
  ring

#print axioms tilted_fairLaw_limit
#print axioms gaussian_shift_test
#print axioms local_countGaussian_test_limit
end
end MathProofs.SequentialRobustLearning
