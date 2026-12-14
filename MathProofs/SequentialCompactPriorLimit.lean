import MathProofs.SequentialCompactCoefficients
import MathProofs.SequentialLocalPosterior
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Weakly convergent compactly supported priors and the actual posterior ratio. -/
open scoped Topology Uniformity
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem compact_integral_moving {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {f : ℕ → X → ℝ} {g : X → ℝ} (hg : Continuous g)
    (hf : ∀ᶠ n in atTop, Continuous (f n))
    (hU : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |f n x-g x| < ε) :
    Tendsto (fun n ↦ ∫ x, f n x ∂(μ n : Measure X)) atTop
      (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
  obtain ⟨K,hK⟩ := (isCompact_univ.image hg.abs).bddAbove
  have hB : ∀ x : X, |g x| ≤ K := fun x ↦ hK ⟨x,mem_univ x,rfl⟩
  let G : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (2*K) (fun x y ↦ by
    change |g x-g y| ≤ 2*K
    rw [sub_eq_add_neg]
    refine (abs_add_le (g x) (-g y)).trans ?_
    rw [abs_neg]
    linarith [hB x,hB y])
  have hG := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ G
  change Tendsto (fun n ↦ ∫ x, g x ∂(μ n : Measure X)) atTop
    (𝓝 (∫ x, g x ∂(ν : Measure X))) at hG
  have hD : Tendsto (fun n ↦ (∫ x, f n x ∂(μ n : Measure X)) -
      (∫ x, g x ∂(μ n : Measure X))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hf,hU (ε/2) (by positivity)] with n hfn hUn
    rw [Real.dist_eq,sub_zero,← integral_sub
      (hfn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (f n)))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))]
    have h := norm_integral_le_of_norm_le_const (μ := (μ n : Measure X))
      (Eventually.of_forall (fun x ↦ (by simpa [Real.norm_eq_abs] using (hUn x).le :
        ‖f n x-g x‖ ≤ ε/2)))
    exact (by simpa [Real.norm_eq_abs] using h : |∫ x, (f n x-g x) ∂(μ n : Measure X)| ≤ ε/2) |>.trans_lt (by linarith)
  simpa only [sub_add_cancel,zero_add] using hD.add hG

private theorem compact_parameter_uniform {X P : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace P] {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀))
    {F : X × P → ℝ} (hF : ∀ x, ContinuousAt F (x,p₀)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |F (x,p n)-F (x,p₀)| < ε := by
  intro ε hε
  have hK : IsCompact (univ ×ˢ {p₀} : Set (X × P)) := isCompact_univ.prod isCompact_singleton
  have hC : ∀ q ∈ (univ ×ˢ {p₀} : Set (X × P)), ContinuousAt F q := by
    rintro ⟨x,y⟩ h
    have h' : y = p₀ := h.2
    simpa [h'] using hF x
  have hs : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ :=
    Metric.mem_uniformity_dist.2 ⟨ε,hε,fun _ _ h ↦ h⟩
  obtain ⟨δ,hδ,hclose⟩ :=
    Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt F hC hs)
  filter_upwards [Metric.tendsto_nhds.mp hp δ hδ] with n hn x
  have hd : dist (x,p₀) (x,p n) < δ := by simpa [dist_prod_same_left,dist_comm] using hn
  have h := hclose hd (show (x,p₀) ∈ univ ×ˢ {p₀} from ⟨mem_univ _,rfl⟩)
  simpa [Real.dist_eq,abs_sub_comm] using h

abbrev StrengthInterval (A : ℝ) := ↥(Icc (0:ℝ) A)

private theorem compact_strength {A : ℝ} : CompactSpace (StrengthInterval A) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

def likelihoodKernel (signed : Bool) (a s z u : ℝ) : ℝ :=
  Real.exp (timeStrengthJet 0 ((a,s),u)) *
    (if signed then Real.sinh (timeStrengthJet 1 ((a,s),u)*z)/2
     else Real.cosh (timeStrengthJet 1 ((a,s),u)*z))

private theorem logStep_contAt {x : ℝ} (hx : x < 1) : ContinuousAt logStep x := by
  by_cases h : x = 0
  · simpa [h] using logStep_continuousAt_zero
  · have H := ((Real.continuousAt_log (show 1-x ≠ 0 by linarith)).comp
      (by fun_prop : ContinuousAt (fun b : ℝ ↦ 1-b) x)).div continuousAt_id h
    apply H.congr
    filter_upwards [eventually_ne_nhds h] with y hy
    simp [logStep,Function.update_of_ne hy,Function.comp_def]

private theorem atanhStep_contAt {x : ℝ} (hx : |x| < 1) : ContinuousAt atanhStep x := by
  by_cases h : x = 0
  · simpa [h] using atanhStep_continuousAt_zero
  · have hp := (Real.continuousAt_log (show 1+x ≠ 0 by linarith [(abs_lt.mp hx).1])).comp
      (by fun_prop : ContinuousAt (fun b : ℝ ↦ 1+b) x)
    have hm := (Real.continuousAt_log (show 1-x ≠ 0 by linarith [(abs_lt.mp hx).2])).comp
      (by fun_prop : ContinuousAt (fun b : ℝ ↦ 1-b) x)
    apply (((hp.sub hm).div_const 2).div continuousAt_id h).congr
    filter_upwards [eventually_ne_nhds h] with y hy
    simp [atanhStep,Function.update_of_ne hy]

theorem likelihoodKernel_contAt (b : Bool) (p : ℝ × ℝ × ℝ × ℝ) (h : |p.1*p.2.2.2| < 1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ likelihoodKernel b q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  have hX : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1*q.2.2.2) p := by fun_prop
  have hSq : (p.1*p.2.2.2)^2 < 1 := by
    nlinarith [abs_nonneg (p.1*p.2.2.2),sq_abs (p.1*p.2.2.2)]
  have hL := ContinuousAt.comp (f := fun q : ℝ × ℝ × ℝ × ℝ ↦ (q.1*q.2.2.2)^2) (g := logStep) (logStep_contAt hSq) (hX.pow 2)
  have hA := ContinuousAt.comp (f := fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1*q.2.2.2) (g := atanhStep) (atanhStep_contAt h) hX
  have ha : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) p := by fun_prop
  have hs : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) p := by fun_prop
  have hz : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) p := by fun_prop
  have hR := (((hs.mul (ha.pow 2)).div_const 2).mul hL).rexp
  have hK := (((ha.mul hs.sqrt).mul hA).mul hz)
  cases b
  · simpa [likelihoodKernel,timeStrengthJet,Function.comp_def] using hR.mul (Real.continuous_cosh.continuousAt.comp hK)
  · simpa [likelihoodKernel,timeStrengthJet,Function.comp_def] using hR.mul
      ((Real.continuous_sinh.continuousAt.comp hK).div_const 2)

theorem compactPrior_kernel_param_limit {A : ℝ} {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {q z u : ℕ → ℝ} {s z₀ u₀ : ℝ}
    (hs : Tendsto q atTop (𝓝 s)) (hz : Tendsto z atTop (𝓝 z₀))
    (hu : Tendsto u atTop (𝓝 u₀)) (hA₀ : |A*u₀| < 1) (b : Bool) :
    Tendsto (fun T ↦ ∫ a : StrengthInterval A,
      likelihoodKernel b a (q T) (z T) (u T) ∂(μ T : Measure _))
      atTop (𝓝 (∫ a : StrengthInterval A, likelihoodKernel b a s z₀ u₀ ∂(ν : Measure _))) := by
  letI : CompactSpace (StrengthInterval A) := compact_strength
  let p : ℕ → ℝ × ℝ × ℝ := fun T ↦ (q T,z T,u T)
  let F : StrengthInterval A × (ℝ × ℝ × ℝ) → ℝ :=
    fun q ↦ likelihoodKernel b q.1 q.2.1 q.2.2.1 q.2.2.2
  have hp : Tendsto p atTop (𝓝 (s,z₀,u₀)) :=
    hs.prodMk_nhds (hz.prodMk_nhds hu)
  have hF (q : StrengthInterval A × (ℝ × ℝ × ℝ)) (hq : |(q.1:ℝ)*q.2.2.2| < 1) :
      ContinuousAt F q := by
    exact ContinuousAt.comp (f := fun y : StrengthInterval A × (ℝ × ℝ × ℝ) ↦ ((y.1:ℝ),y.2))
      (likelihoodKernel_contAt b ((q.1:ℝ),q.2) hq) (by fun_prop)
  have hsmall (v : ℝ) (h : |A*v| < 1) (a : StrengthInterval A) : |(a:ℝ)*v| < 1 := by
    have hA : |(a:ℝ)| ≤ |A| := (by rw [abs_of_nonneg a.2.1]; exact a.2.2.trans (le_abs_self A))
    rw [abs_mul] at h ⊢
    exact (mul_le_mul_of_nonneg_right hA (abs_nonneg _)).trans_lt h
  have hU : ∀ᶠ n in atTop, |A*u n| < 1 :=
    (hu.const_mul A).abs.eventually (p := fun v ↦ v < 1) (gt_mem_nhds hA₀)
  apply compact_integral_moving hμ
  · apply continuous_iff_continuousAt.2
    intro a
    exact ContinuousAt.comp (f := fun x : StrengthInterval A ↦ (x,s,z₀,u₀)) (g := F)
      (hF (a,s,z₀,u₀) (hsmall _ hA₀ a)) (by fun_prop)
  · filter_upwards [hU] with T hT
    apply continuous_iff_continuousAt.2
    intro a
    exact ContinuousAt.comp (f := fun x : StrengthInterval A ↦ (x,p T)) (g := F)
      (hF (a,p T) (hsmall _ hT a)) (by fun_prop)
  · exact compact_parameter_uniform hp (fun a ↦ hF (a,s,z₀,u₀) (hsmall _ hA₀ a))

theorem compactPrior_kernel_limit {A : ℝ} {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {t : ℕ → ℕ} {s : ℝ} {z : ℕ → ℝ} {z₀ : ℝ}
    (hs : Tendsto (fun T ↦ timeRatio T (t T)) atTop (𝓝 s))
    (hz : Tendsto z atTop (𝓝 z₀)) (b : Bool) :
    Tendsto (fun T ↦ ∫ a : StrengthInterval A,
      likelihoodKernel b a (timeRatio T (t T)) (z T) (localAccuracy T 1) ∂(μ T : Measure _))
      atTop (𝓝 (∫ a : StrengthInterval A, likelihoodKernel b a s z₀ 0 ∂(ν : Measure _))) := by
  exact compactPrior_kernel_param_limit hμ hs hz (localAccuracy_tendsto_zero tendsto_const_nhds) (by simp) b

#print axioms compactPrior_kernel_param_limit
#print axioms compactPrior_kernel_limit
end
end MathProofs.SequentialRobustLearning
