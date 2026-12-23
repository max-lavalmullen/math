import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! A compact metric space admits at most one probability invariant under a
common transitive family of isometries. No topology on the isometry group and
no separate Haar construction are required. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem compact_homogeneous_probability_unique {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (trans : ∀ x y : X, ∃ T : X → X, Isometry T ∧ T x = y ∧
      MeasurePreserving T μ μ ∧ MeasurePreserving T ν ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  obtain ⟨p,hp⟩ := μ.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  apply eq_of_abs_sub_le_all
  intro ε e0
  obtain ⟨r,r0,distf⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) ε e0
  let k (x y : X) : ℝ := max 0 (r - dist x y)
  have ksym (x y : X) : k x y = k y x := by simp [k,dist_comm x y]
  have k0 (x y : X) : 0 ≤ k x y := le_max_left _ _
  have kr (x y : X) : k x y ≤ r := max_le r0.le (sub_le_self _ dist_nonneg)
  have kc : Continuous (Function.uncurry k) :=
    continuous_const.max (continuous_const.sub (continuous_fst.dist continuous_snd))
  have ki (η : Measure X) [IsFiniteMeasure η] (x : X) : Integrable (k x) η :=
    Integrable.of_bound ((kc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      r (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (k0 x y)]; exact kr x y)
  have kp (η : Measure X) (inv : ∀ a b : X, ∃ T : X → X, Isometry T ∧ T a = b ∧
      MeasurePreserving T η η) (x : X) : (∫ y, k x y ∂η) = ∫ y, k p y ∂η := by
    obtain ⟨T,Ti,Tx,TP⟩ := inv x p
    rw [← TP.integral_comp Ti.isClosedEmbedding.measurableEmbedding (k p)]
    congr 1
    funext y
    change k x y = k p (T y)
    rw [← Tx]
    exact congrArg (fun d : ℝ ↦ max 0 (r-d)) (Ti.dist_eq x y).symm
  have aμ (x : X) := kp μ (fun a b ↦ by obtain ⟨T,ti,tb,tm,_⟩ := trans a b; exact ⟨T,ti,tb,tm⟩) x
  have aν (x : X) := kp ν (fun a b ↦ by obtain ⟨T,ti,tb,_,tn⟩ := trans a b; exact ⟨T,ti,tb,tn⟩) x
  let a := ∫ y, k p y ∂μ
  let b := ∫ y, k p y ∂ν
  have ap : 0 < a := by
    have an : 0 ≤ a := integral_nonneg (k0 p)
    by_contra! H
    have az := (integral_eq_zero_iff_of_nonneg (k0 p) (ki μ p)).mp (le_antisymm H an)
    have m := (Measure.mem_support_iff_forall p).mp hp (Metric.ball p r) (Metric.ball_mem_nhds p r0)
    have n : ∀ᵐ y ∂μ, y ∉ Metric.ball p r := by
      filter_upwards [az] with y hy hy'
      have P : 0 < k p y := lt_of_lt_of_le (sub_pos.mpr
        (show dist p y < r by simpa only [dist_comm p y] using hy')) (le_max_right _ _)
      exact P.ne' hy
    exact m.ne' (by simpa only [not_not, setOf_mem_eq] using ae_iff.mp n)
  have prodI (l : X × X → ℝ) (lc : Continuous l) (M : ℝ) (lb : ∀ q, ‖l q‖ ≤ M) :
      Integrable l (μ.prod ν) :=
    Integrable.of_bound lc.aestronglyMeasurable M (ae_of_all _ lb)
  have ab : a = b := by
    have sw := integral_integral_swap (f := k) (prodI _ kc r fun q ↦ by
      change ‖k q.1 q.2‖ ≤ r
      rw [Real.norm_of_nonneg (k0 q.1 q.2)]; exact kr q.1 q.2)
    simp_rw [aν] at sw
    have h (y : X) : (∫ x, k x y ∂μ) = a := by
      simp_rw [ksym _ y]
      exact aμ y
    simp_rw [h,integral_const] at sw
    simpa [a,b,measureReal_def] using sw.symm
  have fI (η : Measure X) [IsFiniteMeasure η] : Integrable (⇑f) η :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  have swf := integral_integral_swap (f := fun x y ↦ k x y * f x) (prodI (fun q ↦ k q.1 q.2 * f q.1)
    (kc.mul (f.continuous.comp continuous_fst)) (r * ‖f‖) fun q ↦ by
      rw [norm_mul, Real.norm_of_nonneg (k0 q.1 q.2)]
      exact mul_le_mul (kr q.1 q.2) (f.norm_coe_le_norm _) (norm_nonneg _) r0.le)
  change (∫ x, (∫ y, k x y * f x ∂ν) ∂μ) = ∫ y, (∫ x, k x y * f x ∂μ) ∂ν at swf
  let F (y : X) := ∫ x, k x y * f x ∂μ
  have FI : Integrable F ν := (prodI (fun q ↦ k q.1 q.2 * f q.1)
    (kc.mul (f.continuous.comp continuous_fst)) (r * ‖f‖) fun q ↦ by
      rw [norm_mul, Real.norm_of_nonneg (k0 q.1 q.2)]
      exact mul_le_mul (kr q.1 q.2) (f.norm_coe_le_norm _) (norm_nonneg _) r0.le).swap.integral_prod_left
  have lhs (x : X) : (∫ y, k x y * f x ∂ν) = a * f x := by
    rw [integral_mul_const,aν]
    exact congrArg (· * f x) ab.symm
  simp_rw [lhs,integral_const_mul] at swf
  have G (y : X) : ‖F y - a * f y‖ ≤ a * ε := by
    have J (u : X → ℝ) (um : Measurable u) (C : ℝ) (ub : ∀ x, ‖u x‖ ≤ C) :
        Integrable (fun x ↦ k x y * u x) μ := by
      simp_rw [ksym _ y]
      simpa [mul_comm] using (ki μ y).bdd_mul' um.aestronglyMeasurable (ae_of_all _ ub)
    have J1 := J f f.continuous.measurable ‖f‖ f.norm_coe_le_norm
    have J2 := J (fun _ ↦ f y) measurable_const ‖f y‖ (fun _ ↦ le_rfl)
    have bound (x : X) : ‖k x y * f x - k x y * f y‖ ≤ k x y * ε := by
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (k0 x y)]
      by_cases h : dist x y < r
      · exact mul_le_mul_of_nonneg_left ((show dist (f x) (f y) < ε from distf h).le) (k0 x y)
      · simp [k, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
    have A : (∫ x, k x y ∂μ) = a := by
      simp_rw [ksym _ y]
      exact aμ y
    rw [← A,← integral_mul_const,← integral_sub J1 J2]
    exact (norm_integral_le_integral_norm _).trans (by
      rw [← integral_mul_const]
      apply integral_mono (J1.sub J2).norm
      · simpa [ksym _ y] using (ki μ y).mul_const ε
      · exact bound)
  have B : ‖(∫ x, f x ∂μ) - ∫ y, f y ∂ν‖ ≤ ε := by
    have P : ‖a * (∫ x, f x ∂μ) - a * (∫ y, f y ∂ν)‖ ≤ a * ε := by
      rw [swf,← integral_const_mul,← integral_sub FI ((fI ν).const_mul a)]
      exact (norm_integral_le_integral_norm _).trans
        (by simpa [measureReal_def] using
          (integral_mono_of_nonneg (ae_of_all ν fun _ ↦ norm_nonneg _)
            (integrable_const (a * ε)) (ae_of_all _ G)))
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg ap.le] at P
    exact (mul_le_mul_left ap).mp P
  exact B

#print axioms compact_homogeneous_probability_unique
end
end WassersteinHarmonicMapUniqueness
