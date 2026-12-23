import MathProofs.SequentialFixedOptimalPriorFamily

/-! Quantizing near two contacts reduces weak compactness to one scalar mass. -/
open scoped Topology Classical
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1200000

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem integral_cut_quantization (μ : ProbabilityMeasure X) (S U : Set X)
    (hS : MeasurableSet S) (hU : MeasurableSet U) (f : BoundedContinuousFunction X ℝ) (x₀ x₁ : X)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ x ∈ U, |f x - (if x ∈ S then f x₀ else f x₁)| ≤ ε) :
    let m := (μ : Measure X).real S
    |(∫ x, f x ∂(μ : Measure X)) - (m*f x₀+(1-m)*f x₁)| ≤
      ε + (μ : Measure X).real Uᶜ * (2*‖f‖) := by
  classical
  dsimp only
  let M : Measure X := μ
  letI : IsProbabilityMeasure M := μ.2
  let g := fun x : X ↦ S.indicator (fun _ ↦ f x₀) x + Sᶜ.indicator (fun _ ↦ f x₁) x
  let h := Uᶜ.indicator (fun _ : X ↦ 2*‖f‖)
  have hg (x : X) : g x = if x ∈ S then f x₀ else f x₁ := by
    by_cases hx : x ∈ S <;> simp [g,hx]
  have hi₀ : Integrable (S.indicator (fun _ ↦ f x₀)) M := (integrable_const _).indicator hS
  have hi₁ : Integrable (Sᶜ.indicator (fun _ ↦ f x₁)) M := (integrable_const _).indicator hS.compl
  have hgi : Integrable g M := hi₀.add hi₁
  have hfi : Integrable f M := f.integrable (μ := M)
  have hHi : Integrable h M := (integrable_const _).indicator hU.compl
  have hB (x : X) : ‖f x-g x‖ ≤ ε+h x := by
    by_cases hx : x ∈ U
    · simpa [h,hx,hg,Real.norm_eq_abs] using ha x hx
    · have hgB : ‖g x‖ ≤ ‖f‖ := by
        rw [hg]
        split <;> exact f.norm_coe_le_norm _
      have H := (norm_sub_le (f x) (g x)).trans (add_le_add (f.norm_coe_le_norm x) hgB)
      simp only [h,indicator_of_mem (show x ∈ Uᶜ from hx)]
      linarith only [H,hε]
  have hG : ∫ x, g x ∂M = M.real S*f x₀+(1-M.real S)*f x₁ := by
    dsimp only [g]
    rw [integral_add hi₀ hi₁,integral_indicator_const _ hS,integral_indicator_const _ hS.compl,
      measureReal_compl hS]
    simp [smul_eq_mul]
  change |(∫ x, f x ∂M) - (M.real S*f x₀+(1-M.real S)*f x₁)| ≤ ε+M.real Uᶜ*(2*‖f‖)
  rw [←hG,←integral_sub hfi hgi,←Real.norm_eq_abs]
  have hI := norm_integral_le_of_norm_le ((integrable_const ε).add hHi)
    (Eventually.of_forall hB)
  change ‖∫ x, f x - g x ∂M‖ ≤ ∫ x, ε + h x ∂M at hI
  rw [integral_add (integrable_const ε) hHi] at hI
  simpa [h,integral_indicator_const _ hU.compl,smul_eq_mul] using hI

variable {I : Type*} {l : Filter I}

/-- A separated cut is locally constant at the contacts. If the mass
away from every neighborhood of those contacts vanishes, convergence
of the cut mass determines the limits of all bounded continuous tests. -/
theorem integral_tendsto_of_two_contact_concentration
    (ν : I → ProbabilityMeasure X) (S : Set X) (hS : MeasurableSet S)
    {x₀ x₁ : X} (h₀ : S ∈ 𝓝 x₀) (h₁ : Sᶜ ∈ 𝓝 x₁)
    (hC : ∀ U : Set X, IsOpen U → x₀ ∈ U → x₁ ∈ U →
      Tendsto (fun i ↦ (ν i : Measure X).real Uᶜ) l (𝓝 0))
    {m : ℝ} (hm : Tendsto (fun i ↦ (ν i : Measure X).real S) l (𝓝 m))
    (f : BoundedContinuousFunction X ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂(ν i : Measure X)) l (𝓝 (m*f x₀+(1-m)*f x₁)) := by
  classical
  let q (i : I) := (ν i : Measure X).real S
  let g (i : I) := q i*f x₀+(1-q i)*f x₁
  have hg : Tendsto g l (𝓝 (m*f x₀+(1-m)*f x₁)) :=
    (hm.mul_const _).add ((tendsto_const_nhds.sub hm).mul_const _)
  suffices H : Tendsto (fun i ↦ (∫ x, f x ∂(ν i : Measure X))-g i) l (𝓝 0) by
    simpa only [zero_add,sub_add_cancel] using H.add hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  let G₀ := f ⁻¹' Metric.ball (f x₀) (ε/3)
  let G₁ := f ⁻¹' Metric.ball (f x₁) (ε/3)
  have hG₀ : IsOpen G₀ := Metric.isOpen_ball.preimage f.continuous
  have hG₁ : IsOpen G₁ := Metric.isOpen_ball.preimage f.continuous
  have hxG₀ : x₀ ∈ G₀ := by simp [G₀,Metric.mem_ball,show 0 < ε/3 by positivity]
  have hxG₁ : x₁ ∈ G₁ := by simp [G₁,Metric.mem_ball,show 0 < ε/3 by positivity]
  let U₀ := interior S ∩ G₀
  let U₁ := interior (Sᶜ) ∩ G₁
  let U := U₀ ∪ U₁
  have hU : IsOpen U := (isOpen_interior.inter hG₀).union (isOpen_interior.inter hG₁)
  have hxU₀ : x₀ ∈ U := Or.inl ⟨mem_interior_iff_mem_nhds.mpr h₀,hxG₀⟩
  have hxU₁ : x₁ ∈ U := Or.inr ⟨mem_interior_iff_mem_nhds.mpr h₁,hxG₁⟩
  have ha : ∀ x ∈ U, |f x-(if x ∈ S then f x₀ else f x₁)| ≤ ε/3 := by
    rintro x (hx|hx)
    · rw [if_pos (interior_subset hx.1)]
      simpa only [Real.dist_eq] using (show dist (f x) (f x₀) < ε/3 from hx.2).le
    · rw [if_neg (show x ∉ S from interior_subset hx.1)]
      simpa only [Real.dist_eq] using (show dist (f x) (f x₁) < ε/3 from hx.2).le
  have H := (hC U hU hxU₀ hxU₁).mul_const (2*‖f‖)
  rw [zero_mul] at H
  filter_upwards [H.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))] with i hi
  rw [Real.dist_eq,sub_zero]
  have hb := integral_cut_quantization (ν i) S U hS hU.measurableSet f x₀ x₁
    (show 0 ≤ ε/3 by positivity) ha
  change |(∫ x, f x ∂(ν i : Measure X))-g i| ≤ ε/3+(ν i : Measure X).real Uᶜ*(2*‖f‖) at hb
  linarith only [hb,hi,hε]

def compactTwoContact (x₀ x₁ : X) (m : ℝ) (hm : m ∈ Icc 0 1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal m • Measure.dirac x₀ + ENNReal.ofReal (1-m) • Measure.dirac x₁, by
    constructor
    simp only [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem,
      mem_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add hm.1 (sub_nonneg.mpr hm.2),add_sub_cancel]
    exact ENNReal.ofReal_one⟩

theorem integral_compactTwoContact (x₀ x₁ : X) (m : ℝ) (hm : m ∈ Icc 0 1)
    (f : BoundedContinuousFunction X ℝ) :
    (∫ x, f x ∂(compactTwoContact x₀ x₁ m hm : Measure X)) = m*f x₀+(1-m)*f x₁ := by
  have e₀ : Integrable f (Measure.dirac x₀) := integrable_dirac (by simp)
  have e₁ : Integrable f (Measure.dirac x₁) := integrable_dirac (by simp)
  change (∫ x, f x ∂(ENNReal.ofReal m • Measure.dirac x₀ +
    ENNReal.ofReal (1-m) • Measure.dirac x₁)) = _
  rw [integral_add_measure (e₀.smul_measure ENNReal.ofReal_ne_top)
    (e₁.smul_measure ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal hm.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hm.2),smul_eq_mul]

theorem exists_two_contact_weak_subseq
    (ν : ℕ → ProbabilityMeasure X) (S : Set X) (hS : MeasurableSet S)
    {x₀ x₁ : X} (h₀ : S ∈ 𝓝 x₀) (h₁ : Sᶜ ∈ 𝓝 x₁)
    (hC : ∀ U : Set X, IsOpen U → x₀ ∈ U → x₁ ∈ U →
      Tendsto (fun i ↦ (ν i : Measure X).real Uᶜ) atTop (𝓝 0)) :
    ∃ (m : ℝ) (hm : m ∈ Icc 0 1) (j : ℕ → ℕ), StrictMono j ∧
      Tendsto (ν ∘ j) atTop (𝓝 (compactTwoContact x₀ x₁ m hm)) := by
  have hM (i : ℕ) : (ν i : Measure X).real S ∈ Icc 0 1 := by
    refine ⟨measureReal_nonneg,?_⟩
    have h := measureReal_mono (μ := (ν i : Measure X)) (subset_univ S)
    simpa using h
  obtain ⟨m,hm,j,hj,hJ⟩ := isCompact_Icc.tendsto_subseq hM
  refine ⟨m,hm,j,hj,?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [integral_compactTwoContact]
  exact integral_tendsto_of_two_contact_concentration (ν ∘ j) S hS h₀ h₁
    (fun U hU hu₀ hu₁ ↦ (hC U hU hu₀ hu₁).comp hj.tendsto_atTop) hJ f

#print axioms integral_cut_quantization
#print axioms integral_tendsto_of_two_contact_concentration
#print axioms exists_two_contact_weak_subseq
end
end MathProofs.SequentialRobustLearning
