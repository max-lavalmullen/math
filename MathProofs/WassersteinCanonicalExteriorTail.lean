import MathProofs.WassersteinCanonicalExteriorGeometric
import MathProofs.WassersteinGeometricCapTail

/-! Actual far-cap decay for the canonical weak-lift harmonic measure
of a rigid bounded Lipschitz source. Smooth upper cutoffs for the cap
complement avoid any unproved comparison for discontinuous data. -/
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ContDiff Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem canonical_rigid_nontangential_cap_tail {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ) :
    NontangentialCapTail κ := by
  obtain ⟨ρ,hρ,r₀,hr₀,decay⟩ := canonical_rigid_exterior_geometric_decay oΩ bΩ ch hR sub κ rep
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  intro M _ γ γ0
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2
  obtain ⟨n,hn⟩ := (lim.eventually (Iio_mem_nhds γ0)).exists
  let A : ℝ := 2*8^n
  have A0 : 0 < A := by dsimp [A]; positivity
  have notin : y ∉ Ω := by
    have h : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
    exact h.2
  have ht : Tendsto (fun x : E ↦ A*dist x y) (𝓝[inwardApproachRegion Ω y M] y) (𝓝 0) := by
    have c : Continuous (fun x : E ↦ A*dist x y) := continuous_const.mul (continuous_id.dist continuous_const)
    simpa only [dist_self,mul_zero] using (c.continuousAt (x:=y)).mono_left
      (nhdsWithin_le_nhds (s:=inwardApproachRegion Ω y M))
  refine ⟨A,A0,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (Iio_mem_nhds hr₀)] with x hx ht'
  have dx : 0 < dist x y := dist_pos.mpr (fun e ↦ notin (e ▸ hx.1))
  have q := decay y hy (A*dist x y) ⟨mul_pos A0 dx,ht'⟩ n ⟨x,hx.1⟩
    (by change dist x y ≤ (A*dist x y)/A; rw [mul_div_cancel_left₀ _ A0.ne'])
  unfold extendedAmbientHarmonicFiber nontangentialCap
  rw [dif_pos hx.1]
  exact q.trans_lt hn

#print axioms canonical_rigid_exterior_geometric_decay
#print axioms canonical_rigid_nontangential_cap_tail
end
end WassersteinHarmonicMapUniqueness
