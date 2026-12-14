import MathProofs.WassersteinBoundaryContractionIteration
import MathProofs.WassersteinPoissonNontangentialCriterion

/-! The far-cap bound used for bounded Borel boundary data already
follows from a scale-independent contraction. No logarithmic
interpolation to a named Hölder exponent is necessary. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem extendedAmbientHarmonicFiber_real_le_one {Ω : Set E} (κ : Kernel Ω (frontier Ω))
    [IsMarkovKernel κ] (x : E) (J : Set E) :
    (extendedAmbientHarmonicFiber κ x).real J ≤ 1 := by
  let μ := extendedAmbientHarmonicFiber κ x
  letI : IsProbabilityMeasure μ := extendedAmbientHarmonicFiber_probability κ x
  exact (measureReal_mono (subset_univ J)).trans_eq (by simp)

theorem nontangential_cap_tail_of_scale_contraction {Ω : Set E} (oΩ : IsOpen Ω)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (h : ∀ᵐ y ∂sourceSurface Ω, ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ R > 0,
      ∀ r ∈ Ioo (0:ℝ) R, ∀ s ∈ Ioc (0:ℝ) r, ∀ M ≥ 0,
        (∀ w ∈ Ω, dist w y ≤ s →
          (extendedAmbientHarmonicFiber κ w).real (closedBall y r)ᶜ ≤ M) →
        ∀ w ∈ Ω, dist w y ≤ s/8 →
          (extendedAmbientHarmonicFiber κ w).real (closedBall y r)ᶜ ≤ ρ*M) :
    NontangentialCapTail κ := by
  filter_upwards [h,ae_restrict_mem isClosed_frontier.measurableSet] with y hy hyb
  intro M _ γ γ0
  obtain ⟨ρ,hρ,R,R0,step⟩ := hy
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2
  obtain ⟨n,hn⟩ := (lim.eventually (Iio_mem_nhds γ0)).exists
  let A : ℝ := 8^n
  have A0 : 0 < A := by dsimp [A]; positivity
  have hyout : y ∉ Ω := by
    have hh : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hyb
    exact hh.2
  have ht : Tendsto (fun x : E ↦ A*dist x y) (𝓝[inwardApproachRegion Ω y M] y) (𝓝 0) := by
    have c : Continuous (fun x : E ↦ A*dist x y) := continuous_const.mul (continuous_id.dist continuous_const)
    simpa only [dist_self,mul_zero] using (c.continuousAt (x:=y)).mono_left
      (nhdsWithin_le_nhds (s:=inwardApproachRegion Ω y M))
  refine ⟨A,A0,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (Iio_mem_nhds R0)] with x hx hxR
  have dx : 0 < dist x y := dist_pos.mpr (fun e ↦ hyout (e ▸ hx.1))
  let r := A*dist x y
  let f (w : E) := (extendedAmbientHarmonicFiber κ w).real (closedBall y r)ᶜ
  have r0 : 0 < r := mul_pos A0 dx
  have B := boundary_contraction_geometry (Ω:=Ω) (y:=y) (f:=f)
    (b:=0) (M:=1) (R:=r) (τ:=8) (ρ:=ρ) r0 (by norm_num) hρ.1.le
    (fun w _ _ ↦ by simpa using extendedAmbientHarmonicFiber_real_le_one κ w (closedBall y r)ᶜ)
    (fun s hs C hC ini w hw dw ↦ by
      simpa using step r ⟨r0,hxR⟩ s hs C hC (by simpa using ini) w hw dw)
    (by norm_num) n x hx.1
    (show dist x y ≤ r/8^n from by
      change dist x y ≤ (A*dist x y)/A
      rw [mul_div_cancel_left₀ _ A0.ne'])
  exact (show f x ≤ ρ^n by simpa using B).trans_lt hn

#print axioms extendedAmbientHarmonicFiber_real_le_one
#print axioms nontangential_cap_tail_of_scale_contraction
end
end WassersteinHarmonicMapUniqueness
