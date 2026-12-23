import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegral
import Mathlib.Analysis.SpecificLimits.Basic
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

/-- Two quantitative mean inequalities imply the exact limiting ordered means. -/
theorem shoulder_mean_limits {a b d : ℕ→ℝ}
    (d0 : ∀ i, 0≤d i) (dlim : Tendsto d atTop (𝓝 0))
    (ha : ∀ i, ((1:ℝ)/2^40)*(a i-optimalA)^2≤d i)
    (hb : ∀ᶠ i in atTop, |b i-(1-a i/2)|≤2*(5*(2:ℝ)^40+1)*d i) :
    Tendsto a atTop (𝓝 optimalA) ∧ Tendsto b atTop (𝓝 (1-optimalA/2)) := by
  have aa : Tendsto a atTop (𝓝 optimalA) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have ep : 0<((1:ℝ)/2^40)*ε^2 := by positivity
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp dlim _ ep
    refine ⟨N,?_⟩
    intro i hi
    have H := hN i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (d0 i)] at H
    rw [Real.dist_eq]
    have Q := ha i
    norm_num at Q H
    have T : (a i-optimalA)^2<ε^2 := by linarith only [Q,H]
    simpa only [abs_of_pos hε] using sq_lt_sq.mp T
  have vv : Tendsto (fun i => 1-a i/2) atTop (𝓝 (1-optimalA/2)) :=
    tendsto_const_nhds.sub (aa.div_const 2)
  refine ⟨aa,?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C : ℝ := 2*(5*(2:ℝ)^40+1)
  have C0 : 0<C := by dsimp [C]; positivity
  obtain ⟨N₁,hN₁⟩ := Metric.tendsto_atTop.mp vv (ε/2) (by linarith)
  obtain ⟨N₂,hN₂⟩ := Metric.tendsto_atTop.mp dlim (ε/(2*C)) (by positivity)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.1 hb
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro i hi
  have V := hN₁ i ((le_max_left _ _).trans hi)
  have D := hN₂ i (((le_max_left _ _).trans (le_max_right _ _)).trans hi)
  have H := hN₃ i (((le_max_right _ _).trans (le_max_right _ _)).trans hi)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (d0 i)] at D
  have CD : C*d i < ε/2 := by
    have T := (lt_div_iff₀ (show 0<2*C by positivity)).1 D
    linarith only [T]
  change |b i-(1-a i/2)| ≤ C*d i at H
  have Q : Dist.dist (b i) (1-a i/2)<ε/2 := by rw [Real.dist_eq]; linarith only [H,CD]
  linarith only [dist_triangle (b i) (1-a i/2) (1-optimalA/2),Q,V]

/-- A sharp-retention sequence of sorted, normalized finite laws has a unique
limiting triple of means.  The law-specific bound is still conditional on
the actual complete root certificate. -/
theorem normalized_finite_shoulder_mean_limits {n m k : ℕ→ℕ}
    (X : (i : ℕ)→Law (n i)) (Y : (i : ℕ)→Law (m i)) (Z : (i : ℕ)→Law (k i))
    (hab : ∀ i, mu (X i)≤mu (Y i)) (hbc : ∀ i, mu (Y i)≤mu (Z i))
    (hc : ∀ i, mu (Z i)=1) (hR : ∀ i, 0<R3 (X i) (Y i) (Z i))
    (root : FlexibleCoverBox unit)
    (lim : Tendsto (fun i => H3 (X i) (Y i) (Z i)/R3 (X i) (Y i) (Z i))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321))) :
    Tendsto (fun i => mu (X i)) atTop (𝓝 optimalA) ∧
    Tendsto (fun i => mu (Y i)) atTop (𝓝 (1-optimalA/2)) := by
  let a i:=mu (X i)
  let b i:=mu (Y i)
  let d i:= -(12*(R3 (X i) (Y i) (Z i)-H3 (X i) (Y i) (Z i))-
    exactK*(3*H3 (X i) (Y i) (Z i)))
  have K := candidate_k_interval
  change 1769950275/10000000000≤exactK ∧ exactK≤1769950277/10000000000 at K
  have K0 : 0≤exactK := by linarith only [K.1]
  have gg (i : ℕ) := ordered_normalized_flexible_stability (X i) (Y i) (Z i)
    (hab i) (hbc i) (hc i) (flexible_cover_to_unit root)
  have Sq (i : ℕ) : ((1:ℝ)/2^40)*(a i-optimalA)^2≤d i := by
    have G := gg i
    unfold stabilityConclusion at G
    have S := stabilityScore_ge_square_extra (X i) (Y i) (Z i) (hab i) (by rw [←hc i]; exact hbc i)
    change (a i-optimalA)^2≤stabilityScore (X i) (Y i) (Z i) at S
    change ((1:ℝ)/2^40)*(a i-optimalA)^2≤_
    have G' : -d i≤-((1:ℝ)/2^40)*stabilityScore (X i) (Y i) (Z i) := by
      dsimp [d]; simpa only [neg_neg] using G
    nlinarith only [G',S]
  have d0 (i : ℕ) : 0≤d i := (mul_nonneg (by positivity) (sq_nonneg _)).trans (Sq i)
  have rr (i : ℕ) : R3 (X i) (Y i) (Z i)≤3 := by
    have G := r3_le_μsum (X i) (Y i) (Z i)
    linarith only [G,hab i,hbc i,hc i]
  let rho : ℝ := (267+4*Real.sqrt 102)/321
  have re : (12+3*exactK)*rho=12 := by
    change (12+3*exactK)*((267+4*Real.sqrt 102)/321)=12
    rw [←sharp_candidate_retention_constant]
    change (12+3*exactK)*(4/(4+exactK))=12
    field_simp [show 4+exactK≠0 by linarith]
    <;> ring
  let e (i : ℕ) := |H3 (X i) (Y i) (Z i)/R3 (X i) (Y i) (Z i)-rho|
  have el : Tendsto e atTop (𝓝 0) := by
    have t := tendsto_iff_dist_tendsto_zero.mp lim
    simpa only [Real.dist_eq] using t
  have dd (i : ℕ) : d i≤3*(12+3*exactK)*e i := by
    let H:=H3 (X i) (Y i) (Z i)
    let R:=R3 (X i) (Y i) (Z i)
    have E : d i=(12+3*exactK)*R*(H/R-rho) := by
      change -(12*(R-H)-exactK*(3*H))=(12+3*exactK)*R*(H/R-rho)
      have r : R≠0 := (hR i).ne'
      calc
        _ = (12+3*exactK)*H-12*R := by ring
        _ = (12+3*exactK)*H-((12+3*exactK)*rho)*R := by rw [re]
        _ = _ := by field_simp [r]; ring
    have A : 0≤(12+3*exactK)*R := mul_nonneg (by linarith) (hR i).le
    have B := mul_le_mul_of_nonneg_left (le_abs_self (H/R-rho)) A
    have C := mul_le_mul_of_nonneg_right (rr i) (mul_nonneg (by linarith : 0≤12+3*exactK) (abs_nonneg (H/R-rho)))
    rw [E]
    dsimp [e]
    calc
      _ ≤ (12+3*exactK)*R*|H/R-rho| := B
      _ ≤ 3*(12+3*exactK)*|H/R-rho| := by nlinarith only [C]
  have T : Tendsto (fun i => 3*(12+3*exactK)*e i) atTop (𝓝 0) :=
    by simpa only [mul_zero] using el.const_mul (3*(12+3*exactK))
  have dl : Tendsto d atTop (𝓝 0) := squeeze_zero d0 dd T
  have near : ∀ᶠ i in atTop, d i < ((1:ℝ)/2^40)*(1/25)^2 :=
    (tendsto_order.1 dl).2 _ (by positivity)
  have hb' : ∀ᶠ i in atTop, |b i-(1-a i/2)|≤2*(5*(2:ℝ)^40+1)*d i := by
    filter_upwards [near] with i hi
    exact shoulder_near_optimal (X i) (Y i) (Z i) (hab i) (hbc i) (hc i) root hi
  exact shoulder_mean_limits d0 dl Sq hb'

#print axioms shoulder_mean_limits
#print axioms normalized_finite_shoulder_mean_limits
end
end SharpIntervals
