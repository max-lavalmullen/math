import MathProofs.SequentialOracleSlopePrefixW36
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3500000

private def tanhcW46 (x : ℝ) := (Real.sinh x / Real.cosh x) / x

private theorem tanhc_derivW46 {x : ℝ} (hx : 0 < x) :
    HasDerivAt tanhcW46 ((x - Real.sinh x * Real.cosh x) / (x^2 * Real.cosh x^2)) x := by
  have h := (((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').div (hasDerivAt_id x) hx.ne')
  have e : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa only [pow_two] using Real.cosh_sq_sub_sinh_sq x
  rw [e] at h
  convert h using 1
  simp only [Pi.div_apply,id_eq,mul_one]
  field_simp [(Real.cosh_pos x).ne',hx.ne']
  <;> ring

private theorem tanhc_antiW46 : AntitoneOn tanhcW46 (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun x hx ↦
    (tanhc_derivW46 hx).continuousAt.continuousWithinAt)
  · rw [interior_Ioi]
    exact fun x hx ↦ (tanhc_derivW46 hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(tanhc_derivW46 hx).deriv]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by positivity)
    exact (Real.self_le_sinh_iff.mpr hx.le).trans
      (le_mul_of_one_le_right (Real.sinh_nonneg_iff.mpr hx.le) (Real.one_le_cosh _))

private theorem tanhc_nonnegW46 {x : ℝ} (hx : 0 < x) : 0 ≤ tanhcW46 x := by
  unfold tanhcW46
  exact div_nonneg (div_nonneg (Real.sinh_nonneg_iff.2 hx.le) (Real.cosh_pos _).le) hx.le

private def logProfileW46 (z t : ℝ) := -t/2 - 3 * Real.log (Real.cosh (z * Real.sqrt t))

private theorem logProfile_derivW46 {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    HasDerivAt (logProfileW46 z) (-(1:ℝ)/2 - 3*(z^2/2)*tanhcW46 (z*Real.sqrt t)) t := by
  have h₁ := (Real.hasDerivAt_sqrt ht.ne').const_mul z
  have h₂ := (Real.hasDerivAt_cosh (z*Real.sqrt t)).comp t h₁
  have h₃ := (Real.hasDerivAt_log ((Real.cosh_pos (z * Real.sqrt t)).ne')).comp t h₂
  have h₄ := ((hasDerivAt_id t).neg.div_const 2).sub (h₃.const_mul 3)
  convert h₄ using 1
  simp only [tanhcW46, Function.comp_apply]
  field_simp [hz.ne',(Real.sqrt_pos.2 ht).ne',(Real.cosh_pos (z*Real.sqrt t)).ne']
  <;> ring

private theorem logProfile_convexW46 {z : ℝ} (hz : 0 < z) :
    ConvexOn ℝ (Ici 0) (logProfileW46 z) := by
  have hc : Continuous (logProfileW46 z) := by
    unfold logProfileW46
    have h : Continuous (fun x ↦ Real.cosh (z*Real.sqrt x)) := by fun_prop
    have j := h.log (fun x ↦ (Real.cosh_pos (z * Real.sqrt x)).ne')
    fun_prop
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _) hc.continuousOn
  · rw [interior_Ici]
    exact fun t ht ↦ (logProfile_derivW46 hz ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(logProfile_derivW46 hz hx).deriv,(logProfile_derivW46 hz hy).deriv]
    have h := tanhc_antiW46 (mul_pos hz (Real.sqrt_pos.2 hx))
      (mul_pos hz (Real.sqrt_pos.2 hy)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hz.le)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 3*(z^2/2) by positivity)]

private theorem logProfile_antitoneW46 {z : ℝ} (hz : 0 < z) :
    AntitoneOn (logProfileW46 z) (Ici 0) := by
  have hc : Continuous (logProfileW46 z) := by
    unfold logProfileW46
    have h : Continuous (fun x ↦ Real.cosh (z*Real.sqrt x)) := by fun_prop
    have j := h.log (fun x ↦ (Real.cosh_pos (z * Real.sqrt x)).ne')
    fun_prop
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn
  · rw [interior_Ici]
    exact fun x hx ↦ (logProfile_derivW46 hz hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(logProfile_derivW46 hz hx).deriv]
    have h := tanhc_nonnegW46 (mul_pos hz (Real.sqrt_pos.2 hx))
    linarith only [mul_nonneg (show 0 ≤ 3*(z^2/2) by positivity) h]

private theorem sqrt_concaveW46 : ConcaveOn ℝ (Ici 0) Real.sqrt := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a*x+b*y)
  have hn : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hc : 0 ≤ a * Real.sqrt x + b * Real.sqrt y := by positivity
  have hd := Real.sqrt_nonneg (a*x+b*y)
  apply le_of_pow_le_pow_left₀ two_ne_zero hd
  have he : (a * Real.sqrt x + b * Real.sqrt y)^2 ≤ a*x+b*y := by
    suffices H : (a * Real.sqrt x + b * Real.sqrt y)^2 ≤
        a*(Real.sqrt x)^2+b*(Real.sqrt y)^2 by simpa only [Real.sq_sqrt hx,Real.sq_sqrt hy] using H
    -- Replace the unit coefficient in each pure square by a+b.
    have hV := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x-Real.sqrt y))
    have hE := congrArg (fun t : ℝ ↦ t*(a*(Real.sqrt x)^2+b*(Real.sqrt y)^2)) hab
    dsimp only at hE
    nlinarith only [hV,hE]
  simpa only [Real.sq_sqrt hn] using he

private theorem fourth_profile_convexW46 {z : ℝ} (hz : 0 < z) :
    ConvexOn ℝ (Ici 0) (fun x ↦ Real.exp (logProfileW46 z (Real.sqrt x))) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have h := sqrt_concaveW46.2 hx hy ha hb hab
  change a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a*x+b*y) at h
  have h₁ := logProfile_antitoneW46 hz
    (add_nonneg (mul_nonneg ha (Real.sqrt_nonneg x)) (mul_nonneg hb (Real.sqrt_nonneg y)))
    (Real.sqrt_nonneg _) h
  have h₂ := (logProfile_convexW46 hz).2 (Real.sqrt_nonneg x) (Real.sqrt_nonneg y) ha hb hab
  apply (Real.exp_le_exp.mpr (h₁.trans h₂)).trans
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

def oracleFourthW46 (x : ℝ) : ℝ := oracleH (Real.sqrt (Real.sqrt x))

theorem oracleFourth_continuousW46 : Continuous oracleFourthW46 :=
  continuous_oracleH.comp (Real.continuous_sqrt.comp Real.continuous_sqrt)

private theorem oracle_density_fourth_eqW46 (z : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    oracleSechDensity (Real.sqrt (Real.sqrt x)) z =
      phi z * Real.exp (logProfileW46 z (Real.sqrt x)) := by
  unfold oracleSechDensity oracleE logProfileW46
  rw [Real.exp_sub,Real.sq_sqrt (Real.sqrt_nonneg x),mul_comm z (Real.sqrt (Real.sqrt x)),
    mul_div_assoc,neg_div]
  have e (c : ℝ) (hc : 0 < c) : Real.exp (3*Real.log c) = c^3 := by
    calc
      _ = Real.exp (Real.log c+Real.log c+Real.log c) := by congr 1 <;> ring
      _ = _ := by rw [Real.exp_add,Real.exp_add,Real.exp_log hc]; ring
  rw [e _ (Real.cosh_pos _)]

private theorem oracle_density_intW46 (x : ℝ) :
    Integrable (oracleSechDensity x) (volume.restrict (Ioi (0:ℝ))) := by
  apply integrable_phi.restrict.mono'
  · unfold oracleSechDensity oracleE phi
    have hc : Continuous (fun z : ℝ ↦ Real.exp (-z^2/2) / Real.sqrt (2*Real.pi) *
        Real.exp (-(x^2 / 2)) / Real.cosh (x*z)^3) := by
      fun_prop (disch := exact fun z ↦ pow_ne_zero _ (Real.cosh_pos (x*z)).ne')
    exact hc.aestronglyMeasurable
  · exact ae_of_all _ (fun z ↦ by
      have h := oracleSechDensity_bounds x z
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)

theorem oracleFourth_convexW46 : ConvexOn ℝ (Ici 0) oracleFourthW46 := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change oracleFourthW46 (a*x+b*y) ≤ a*oracleFourthW46 x+b*oracleFourthW46 y
  unfold oracleFourthW46 oracleH
  let f := fun t : ℝ ↦ oracleSechDensity (Real.sqrt (Real.sqrt t))
  have hi (t : ℝ) := oracle_density_intW46 (Real.sqrt (Real.sqrt t))
  change (∫ z in Ioi (0:ℝ), f (a*x+b*y) z) ≤ a*(∫ z in Ioi (0:ℝ), f x z)+b*(∫ z in Ioi (0:ℝ), f y z)
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((hi x).const_mul a) ((hi y).const_mul b)]
  refine integral_mono_ae (hi _) (((hi x).const_mul a).add ((hi y).const_mul b)) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
  have hn : 0 ≤ a*x+b*y := by positivity
  simp only [f,Pi.add_apply,oracle_density_fourth_eqW46 _ hx,oracle_density_fourth_eqW46 _ hy,
    oracle_density_fourth_eqW46 _ hn]
  have H := (fourth_profile_convexW46 hz).2 hx hy ha hb hab
  change Real.exp (logProfileW46 z (Real.sqrt (a*x+b*y))) ≤
    a*Real.exp (logProfileW46 z (Real.sqrt x))+b*Real.exp (logProfileW46 z (Real.sqrt y)) at H
  calc
    _ ≤ phi z * (a*Real.exp (logProfileW46 z (Real.sqrt x))+b*Real.exp (logProfileW46 z (Real.sqrt y))) :=
      mul_le_mul_of_nonneg_left H (phi_pos _).le
    _ = _ := by ring

#print axioms oracleFourth_convexW46
end
end MathProofs.SequentialRobustLearning
