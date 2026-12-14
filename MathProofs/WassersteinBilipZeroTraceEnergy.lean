import MathProofs.WassersteinRigidCollarEnergy
import MathProofs.WassersteinBilipCollarGeometry
import MathProofs.WassersteinZeroTraceChart
import MathProofs.WassersteinDistanceCollarWeakExtension

/-! The actual little-o collar estimate follows from zero inward
representatives and the finite quantitative rigid atlas. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric ContinuousLinearMap
open scoped Topology ENNReal NNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1250000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)

def ZeroObservableApproachOnBilipPlaques (Ω : Set E) (f : E → ℝ) : Prop :=
  ∀ p : InwardBoundaryPlaque Ω, HasLipschitzFaceProjection p →
    (∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) →
    ∀ᵐ x ∂(volume : Measure X).restrict p.B, ∃ u : ℝ → ℝ,
      u =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 p.T)]
        (fun t ↦ f (p.A (x,t+p.g x))) ∧
      Tendsto u (𝓝[Ioc 0 p.T] 0) (𝓝 0)

theorem bilip_collar_energy_of_zero_representatives {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (nΩ : Ωᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ e : E, weakDirectionalDerivative ℒ Ω e f (directionGrad G e))
    (zero : ZeroObservableApproachOnBilipPlaques Ω f)
    {δ : ℕ → ℝ} (dp : ∀ n, 0 < δ n) (da : Antitone δ) (dL : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x in Ω ∩ {x | infDist x Ωᶜ ≤ 4*δ n},(f x)^2) / (δ n)^2)
      atTop (𝓝 0) := by
  obtain ⟨p,S,ε,C,ec,proj,out,_,cov⟩ := finite_rigid_bilip_collar_cover oΩ bΩ nΩ ch
  have iF : Integrable (fun x ↦ (f x)^2) ℒ := by
    simpa [Real.norm_eq_abs,sq_abs] using mf.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  refine normalized_collar_energy_of_finite_strips oΩ S p ε C
    (fun j _ ↦ (ec j).1) (fun j _ ↦ (ec j).2) cov iF (fun _ ↦ sq_nonneg _) dp dL ?_
  intro j _
  let Pj := p j
  let s (n : ℕ) := C j*(5*δ n)
  let t (n : ℕ) := min (s n) Pj.T
  have sp (n : ℕ) : 0 < s n := mul_pos (ec j).2 (mul_pos (by norm_num) (dp n))
  have sL : Tendsto s atTop (𝓝 0) := by
    simpa only [s,mul_zero] using (dL.const_mul (5:ℝ)).const_mul (C j)
  have ta : Antitone t := by
    intro m n hm
    exact min_le_min (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (da hm) (by norm_num : (0:ℝ) ≤ 5)) (ec j).2.le) le_rfl
  have tL : Tendsto t atTop (𝓝 0) := by
    simpa only [t,min_eq_left Pj.Tpos.le] using sL.min (tendsto_const_nhds (x:=Pj.T))
  have H := (weak_zero_representative_strip_energy oΩ bΩ ch mf mg weak Pj.preserving
    Pj.line Pj.mg Pj.mB Pj.Tpos Pj.inside (zero Pj (proj j) (out j))).2
    (s:=t) (fun n ↦ lt_min (sp n) Pj.Tpos) (fun _ ↦ min_le_right _ _) ta tL
  apply H.congr'
  filter_upwards [sL.eventually_lt_const Pj.Tpos] with n hn
  have r : t n = s n := min_eq_left hn.le
  simp only [r,s,Pj]

theorem bilip_zero_representatives_global_weak_zero_extension {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (nΩ : Ωᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ e : E, weakDirectionalDerivative ℒ Ω e f (directionGrad G e))
    (zero : ZeroObservableApproachOnBilipPlaques Ω f)
    {δ : ℕ → ℝ} (dp : ∀ n, 0 < δ n) (da : Antitone δ) (dL : Tendsto δ atTop (𝓝 0))
    (e : E) :
    weakDirectionalDerivative ℒ univ e (Ω.indicator f) (Ω.indicator (directionGrad G e)) := by
  let L : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) e
  have LE (y : E) : L y = inner ℝ y e :=
    InnerProductSpace.toDual_apply.trans (real_inner_comm _ _)
  have mGe : MemLp (directionGrad G e) 2 ℒ := by
    simpa only [Function.comp_def,LE,directionGrad] using L.comp_memLp' mg
  exact weakDirectionalDerivative_zero_extend_of_metric_collar oΩ bΩ nΩ
    (mf.mono_measure Measure.restrict_le_self) (mGe.mono_measure Measure.restrict_le_self)
    (weak e) δ dp dL (bilip_collar_energy_of_zero_representatives oΩ bΩ nΩ ch mf mg weak zero dp da dL)

#print axioms bilip_collar_energy_of_zero_representatives
#print axioms bilip_zero_representatives_global_weak_zero_extension
end
end WassersteinHarmonicMapUniqueness
