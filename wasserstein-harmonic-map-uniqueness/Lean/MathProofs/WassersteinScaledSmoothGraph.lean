import MathProofs.WassersteinSmoothDistanceCutoff

/-! Scaled mollification in the actual product chart's base norm. -/
open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
theorem smooth_graph_uniform_approx_finiteDimensional {g : X → ℝ} {L : ℝ≥0} (lip : LipschitzWith L g)
    {ε : ℝ} (ε0 : 0 < ε) :
    ∃ g' : X → ℝ, ContDiff ℝ ∞ g' ∧ LipschitzWith L g' ∧
      ∀ x, |g' x-g x| ≤ ε := by
  let μ : Measure X := Measure.addHaar
  let ρ := ε / ((L:ℝ)+1)
  have D : 0 < (L:ℝ)+1 := by positivity
  have ρ0 : 0 < ρ := div_pos ε0 D
  let φ : ContDiffBump (0:X) := ⟨ρ/2,ρ,half_pos ρ0,half_lt_self ρ0⟩
  let q := φ.normed μ ⋆[lsmul ℝ ℝ, μ] g
  refine ⟨q, φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    lip.continuous.locallyIntegrable, normed_bump_convolution_lipschitz lip φ μ,?_⟩
  intro x
  rw [← Real.dist_eq]
  apply φ.dist_normed_convolution_le (μ:=μ) lip.continuous.aestronglyMeasurable
  intro z hz
  have B := lip.dist_le_mul z x
  have H := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz).le
    (show 0 ≤ (L:ℝ) by positivity)
  have J : (L:ℝ)*ρ ≤ ε := by
    dsimp [ρ]
    rw [← mul_div_assoc,div_le_iff₀ D]
    nlinarith only [ε0]
  exact B.trans (H.trans J)

theorem smooth_graph_monotone_brackets_finiteDimensional {g : X → ℝ} {L : ℝ≥0}
    (lip : LipschitzWith L g) {s : ℝ} (s0 : 0 < s) :
    ∃ a b : ℕ → X → ℝ,
      (∀ n, ContDiff ℝ ∞ (a n) ∧ ContDiff ℝ ∞ (b n) ∧
        LipschitzWith L (a n) ∧ LipschitzWith L (b n)) ∧
      Monotone a ∧ Antitone b ∧
      ∀ n x, g x-3*(s*(1/4:ℝ)^n) ≤ a n x ∧ a n x ≤ g x-s*(1/4:ℝ)^n ∧
        g x+s*(1/4:ℝ)^n ≤ b n x ∧ b n x ≤ g x+3*(s*(1/4:ℝ)^n) := by
  let δ (n : ℕ) := s * (1/4:ℝ)^n
  have dpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  choose q qs ql qe using (fun n ↦ smooth_graph_uniform_approx_finiteDimensional lip (dpos n))
  let a (n : ℕ) (x : X) := q n x - 2*δ n
  let b (n : ℕ) (x : X) := q n x + 2*δ n
  have bounds (n : ℕ) (x : X) :
      g x-3*δ n ≤ a n x ∧ a n x ≤ g x-δ n ∧
        g x+δ n ≤ b n x ∧ b n x ≤ g x+3*δ n := by
    have e := abs_le.mp (qe n x)
    dsimp [a,b]
    exact ⟨by linarith [e.1],by linarith [e.2],by linarith [e.1],by linarith [e.2]⟩
  have dec (n : ℕ) : 3*δ (n+1) ≤ δ n := by
    change 3*(s*((1/4:ℝ)^(n+1))) ≤ δ n
    rw [pow_succ]
    have eq : s * ((1/4:ℝ)^n * (1/4)) = δ n * (1/4) := by dsimp [δ]; ring
    rw [eq]
    nlinarith only [dpos n]
  refine ⟨a,b,?_,monotone_nat_of_le_succ ?_,antitone_nat_of_succ_le ?_,bounds⟩
  · intro n
    refine ⟨(qs n).sub contDiff_const,(qs n).add contDiff_const,?_,?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [a,dist_sub_right] using (ql n).dist_le_mul x y
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [b,dist_add_right] using (ql n).dist_le_mul x y
  · intro n x
    exact (bounds n x).2.1.trans ((by linarith only [dec n] :
      g x-δ n ≤ g x-3*δ (n+1)).trans (bounds (n+1) x).1)
  · intro n x
    exact (bounds (n+1) x).2.2.2.trans ((by linarith only [dec n] :
      g x+3*δ (n+1) ≤ g x+δ n).trans (bounds n x).2.2.1)

set_option maxHeartbeats 1250000 in
theorem smooth_lip_inner_graph_local_blend_normed {g b χ : X → ℝ} {L K : ℝ≥0} {e : ℝ≥0}
    (gL : LipschitzWith L g) (bL : LipschitzWith L b) (χL : LipschitzWith K χ)
    (range : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (close : ∀ x, g x ≤ b x ∧ b x ≤ g x+e) :
    LipschitzWith (L+K*e) (fun x ↦ (1-χ x)*g x + χ x*b x) ∧
      ∀ x, g x ≤ (1-χ x)*g x+χ x*b x ∧
        (1-χ x)*g x+χ x*b x ≤ g x+e := by
  let c (x : X) := (1-χ x)*g x + χ x*b x
  refine ⟨LipschitzWith.of_dist_le_mul ?_,?_⟩
  · intro x y
    have E0 : c x-c y = (1-χ x)*(g x-g y) + χ x*(b x-b y) +
        (χ x-χ y)*(b y-g y) := by dsimp [c]; ring
    have G := gL.dist_le_mul x y
    have B := bL.dist_le_mul x y
    have C := χL.dist_le_mul x y
    rw [Real.dist_eq] at G B C ⊢
    change |c x-c y| ≤ _ 
    rw [E0]
    have χ0 := (range x).1
    have χ1 := (range x).2
    have e0 := (close y).1
    have e1 := (close y).2
    calc
      _ ≤ (|(1-χ x)*(g x-g y)| + |χ x*(b x-b y)|) +
          |(χ x-χ y)*(b y-g y)| := (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ ((1-χ x)*((L:ℝ)*dist x y)+χ x*((L:ℝ)*dist x y)) +
          ((K:ℝ)*dist x y)*e := by
        simp only [abs_mul,abs_of_nonneg χ0,abs_of_nonneg (sub_nonneg.mpr χ1),
          abs_of_nonneg (sub_nonneg.mpr e0)]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left G (sub_nonneg.mpr χ1))
          (mul_le_mul_of_nonneg_left B χ0)) (mul_le_mul C (by linarith only [e1])
            (sub_nonneg.mpr e0) (mul_nonneg (by positivity) dist_nonneg))
      _ = _ := by push_cast; ring
  · intro x
    have C : c x = g x + χ x*(b x-g x) := by dsimp [c]; ring
    change g x ≤ c x ∧ c x ≤ g x+e
    rw [C]
    have E0 : 0 ≤ b x-g x := sub_nonneg.mpr (close x).1
    have E1 : b x-g x ≤ e := by linarith [(close x).2]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (range x).1 E0),?_⟩
    exact add_le_add_left ((mul_le_mul_of_nonneg_right (range x).2 E0).trans
      (by simpa only [one_mul] using E1)) _

#print axioms smooth_graph_monotone_brackets_finiteDimensional
#print axioms smooth_lip_inner_graph_local_blend_normed
end
end WassersteinHarmonicMapUniqueness
