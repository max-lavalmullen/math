import MathProofs.WassersteinLocalKernelAverages
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import MathProofs.WassersteinCanonicalPoissonRep
import MathProofs.WassersteinNonTangentialUniqueness

/-! On a nontangential cone, tail tightness on caps of size
A * dist(x,y), together with local small-surface-set control there,
implies the exact a.e. boundary values for a bounded Borel Poisson
datum. This reduction does not assert either estimate for Lipschitz
domains. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1700000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

def extendedAmbientHarmonicFiber {Ω : Set E} (κ : Kernel Ω (frontier Ω)) (x : E) : Measure E := by
  classical
  exact if hx : x ∈ Ω then ambientHarmonicFiber κ ⟨x,hx⟩ else Measure.dirac x

theorem extendedAmbientHarmonicFiber_probability {Ω : Set E} (κ : Kernel Ω (frontier Ω))
    [IsMarkovKernel κ] (x : E) : IsProbabilityMeasure (extendedAmbientHarmonicFiber κ x) := by
  unfold extendedAmbientHarmonicFiber
  split_ifs with hx
  · exact ambientHarmonicFiber_probability κ ⟨x,hx⟩
  · exact Measure.dirac.isProbabilityMeasure

def nontangentialCap (y x : E) (A : ℝ) : Set E := Metric.closedBall y (A*dist x y)

def NontangentialCapTail {Ω : Set E} (κ : Kernel Ω (frontier Ω)) : Prop :=
  ∀ᵐ y ∂sourceSurface Ω, ∀ M > 0, ∀ γ > 0, ∃ A > 0,
    ∀ᶠ x in 𝓝[inwardApproachRegion Ω y M] y,
      (extendedAmbientHarmonicFiber κ x).real (nontangentialCap y x A)ᶜ < γ

def NontangentialCapSmallSetControl {Ω : Set E} (κ : Kernel Ω (frontier Ω)) : Prop :=
  ∀ᵐ y ∂sourceSurface Ω, ∀ M > 0, ∀ A > 0, ∀ γ > 0, ∃ τ > 0,
    ∀ᶠ x in 𝓝[inwardApproachRegion Ω y M] y,
      ∀ J, MeasurableSet J → J ⊆ nontangentialCap y x A →
        (sourceSurface Ω).real J / (sourceSurface Ω).real (nontangentialCap y x A) < τ →
        (extendedAmbientHarmonicFiber κ x).real J < γ

theorem nontangential_poisson_values_of_cap_estimates {Ω : Set E} (oΩ : IsOpen Ω)
    [IsFiniteMeasure (sourceSurface Ω)] (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (tail : NontangentialCapTail κ) (loc : NontangentialCapSmallSetControl κ)
    {F : E → ℝ} (mF : Measurable F) {C : ℝ} (bF : ∀ y, ‖F y‖ ≤ C)
    {u : E → ℝ} (pu : ∀ x : Ω, u x = ∫ y, F y ∂ambientHarmonicKernel κ x) :
    HasSurfaceNontangentialTrace Ω u F := by
  let σ := sourceSurface Ω
  have iF : Integrable F σ := Integrable.of_bound mF.aestronglyMeasurable C (ae_of_all _ bF)
  have L := (Besicovitch.vitaliFamily σ).ae_tendsto_average_norm_sub iF.locallyIntegrable
  have on : ∀ᵐ y ∂σ, y ∈ frontier Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [L,on,tail,loc] with y ly hy kt kl
  intro M M0
  let Areg := inwardApproachRegion Ω y M
  let l := 𝓝[Areg] y
  have hre : ∀ᶠ x in l, x ∈ Areg := self_mem_nhdsWithin
  have hmem : ∀ᶠ x in l, x ∈ Ω := Filter.Eventually.mono hre (fun _ hx ↦ hx.1)
  have hyout : y ∉ Ω := by
    have hy' : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
    exact hy'.2
  have bd (z : E) : ‖F z-F y‖ ≤ 2*C :=
    (norm_sub_le _ _).trans (by linarith [bF z,bF y])
  have density (A : ℝ) (A0 : 0 < A) (t : ℝ) (t0 : 0 < t) :
      Tendsto (fun x ↦ σ.real ({z | t ≤ ‖F z-F y‖} ∩ nontangentialCap y x A) /
        σ.real (nontangentialCap y x A)) l (𝓝 0) := by
    have H : Continuous (fun x : E ↦ A*dist x y) := continuous_const.mul (continuous_id.dist continuous_const)
    have rlim : Tendsto (fun x : E ↦ A*dist x y) l (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa only [dist_self,mul_zero] using (H.continuousAt (x:=y)).mono_left
          (nhdsWithin_le_nhds (s:=Areg))
      · filter_upwards [hmem] with x hx
        exact mul_pos A0 (dist_pos.mpr (fun e ↦ hyout (e ▸ hx)))
    have AV := ly.comp ((Besicovitch.tendsto_filterAt σ y).comp rlim)
    exact norm_deviation_density_of_average_tendsto σ (fun x ↦ nontangentialCap y x A) mF iF AV t0
  have H := local_kernel_averages_of_tail_and_small_set_control (l:=l)
    (extendedAmbientHarmonicFiber κ) (extendedAmbientHarmonicFiber_probability κ) σ
    (fun A x ↦ nontangentialCap y x A) mF bd (kt M M0) (kl M M0)
    (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) density
  refine H.congr' ?_
  filter_upwards [hmem] with x hx
  change (∫ y, F y ∂extendedAmbientHarmonicFiber κ x) = u x
  rw [extendedAmbientHarmonicFiber,dif_pos hx,pu ⟨x,hx⟩, ambientHarmonicKernel_apply]

theorem nontangential_cap_small_set_of_power_control {Ω : Set E}
    (κ : Kernel Ω (frontier Ω))
    (h : ∀ᵐ y ∂sourceSurface Ω, ∀ M > 0, ∀ A > 0,
      ∃ C α : ℝ, 0 < α ∧ ∀ᶠ x in 𝓝[inwardApproachRegion Ω y M] y,
        ∀ J, MeasurableSet J → J ⊆ nontangentialCap y x A →
          (extendedAmbientHarmonicFiber κ x).real J ≤
            C*((sourceSurface Ω).real J / (sourceSurface Ω).real (nontangentialCap y x A))^α) :
    NontangentialCapSmallSetControl κ := by
  filter_upwards [h] with y hy
  intro M M0 A A0 γ γ0
  obtain ⟨C,α,α0,hy⟩ := hy M M0 A A0
  have c : ContinuousAt (fun z : ℝ ↦ C*z^α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr α0.le))
  obtain ⟨τ,τ0,H⟩ := Metric.continuousAt_iff.mp c γ γ0
  refine ⟨τ,τ0,?_⟩
  filter_upwards [hy] with x hx
  intro J mJ Js hJ
  let r := (sourceSurface Ω).real J/(sourceSurface Ω).real (nontangentialCap y x A)
  have r0 : 0 ≤ r := div_nonneg measureReal_nonneg measureReal_nonneg
  have near : dist r 0 < τ := by rw [dist_zero_right,Real.norm_of_nonneg r0]; exact hJ
  have t := H near
  change dist (C*r^α) (C*0^α) < γ at t
  rw [Real.zero_rpow α0.ne',mul_zero,dist_zero_right] at t
  exact (hx J mJ Js).trans_lt ((Real.le_norm_self _).trans_lt t)

theorem nontangential_cap_tail_of_boundary_power_decay {Ω : Set E} (oΩ : IsOpen Ω)
    (κ : Kernel Ω (frontier Ω))
    (h : ∀ᵐ y ∂sourceSurface Ω, ∃ C α R : ℝ, 0 < α ∧ 0 < R ∧
      ∀ r ∈ Ioo (0:ℝ) R, ∀ x ∈ Ω, dist x y < r →
        (extendedAmbientHarmonicFiber κ x).real (Metric.closedBall y r)ᶜ ≤
          C * (dist x y/r)^α) :
    NontangentialCapTail κ := by
  filter_upwards [h,ae_restrict_mem isClosed_frontier.measurableSet] with y hy hyb
  intro M _ γ γ0
  obtain ⟨C,α,R,α0,R0,decay⟩ := hy
  have c : ContinuousAt (fun z : ℝ ↦ C*z^α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr α0.le))
  obtain ⟨δ,δ0,H⟩ := Metric.continuousAt_iff.mp c γ γ0
  let A := 2+δ⁻¹
  have A1 : 1 < A := by dsimp [A]; linarith [inv_nonneg.mpr δ0.le]
  have A0 : 0 < A := zero_lt_one.trans A1
  have iA : (1:ℝ)/A < δ := by
    apply (div_lt_iff₀ A0).mpr
    dsimp [A]
    rw [mul_add,mul_inv_cancel₀ δ0.ne']
    linarith
  have near : dist (1/A) 0 < δ := by
    rw [dist_zero_right,Real.norm_of_nonneg (by positivity : 0 ≤ 1/A)]
    exact iA
  have num := H near
  change dist (C*(1/A)^α) (C*0^α) < γ at num
  rw [Real.zero_rpow α0.ne',mul_zero,dist_zero_right] at num
  have hyout : y ∉ Ω := by
    have hh : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hyb
    exact hh.2
  have ht : Tendsto (fun x : E ↦ A*dist x y) (𝓝[inwardApproachRegion Ω y M] y) (𝓝 0) := by
    have c' : Continuous (fun x : E ↦ A*dist x y) := continuous_const.mul (continuous_id.dist continuous_const)
    simpa only [dist_self,mul_zero] using (c'.continuousAt (x:=y)).mono_left
      (nhdsWithin_le_nhds (s:=inwardApproachRegion Ω y M))
  refine ⟨A,A0,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (Iio_mem_nhds R0)] with x hx hxR
  have dx : 0 < dist x y := dist_pos.mpr (fun e ↦ hyout (e ▸ hx.1))
  have cross : dist x y < A*dist x y := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right A1 dx
  have B := decay (A*dist x y) ⟨mul_pos A0 dx,hxR⟩ x hx.1 cross
  have eq : dist x y / (A*dist x y) = 1/A := by field_simp [dx.ne'] <;> ring
  rw [eq] at B
  exact B.trans_lt ((Real.le_norm_self _).trans_lt num)

#print axioms extendedAmbientHarmonicFiber_probability
#print axioms nontangential_poisson_values_of_cap_estimates
#print axioms nontangential_cap_small_set_of_power_control
#print axioms nontangential_cap_tail_of_boundary_power_decay
end
end WassersteinHarmonicMapUniqueness
