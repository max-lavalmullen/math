import MathProofs.WassersteinHarmonicCarleson
import MathProofs.WassersteinGreenCapLowerReduction
import MathProofs.WassersteinGreenPositive

import MathProofs.WassersteinGreenCapLower
import MathProofs.WassersteinDepthWitnessCarleson
/-! Quantitative variant exposing the depth of the same corkscrew
proved by the original construction. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 2300000 in
theorem canonicalGreenCandidate_cap_lower_with_witness {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty) (con : IsPreconnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) :
    ∃ C > (0:ℝ), ∃ A > 4, ∃ θ > 0, ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∃ x : Ω, dist (x:E) y ≤ r/2 ∧ θ*r ≤ infDist (x:E) Ωᶜ ∧
      ∀ p : Ω, A*r < dist (p:E) y →
        (ambientHarmonicFiber κ p).real (closedBall y r) ≤
          (C*r^(d+1-2))*canonicalGreenCandidate oΩ κ p x := by
  classical
  obtain ⟨L,L0,A,A2,θ,θ0,S,S0,C⟩ := bounded_rigid_boundary_carleson_with_witness oΩ bΩ ne ch hd
  let T := (∫ x : E, |Δ (⇑(targetUnitBump E)) x| ∂ℒ)
  have T0 : 0 ≤ T := integral_nonneg (fun _ ↦ abs_nonneg _)
  let c := fundamentalFluxConstant (d+1)
  have c0 : 0 < c := fundamentalFluxConstant_pos hd
  refine ⟨c⁻¹*L*(T+1),by positivity,2*A,by linarith,θ,θ0,S/2,half_pos S0,?_⟩
  intro y hy r hr
  have tS : 2*r < S := by linarith [hr.2]
  obtain ⟨x,hx,xy,xd,car⟩ := C y hy (2*r) ⟨by linarith [hr.1],tS⟩
  refine ⟨⟨x,hx⟩,by linarith,(mul_le_mul_of_nonneg_left (by linarith [hr.1]) θ0.le).trans xd,?_⟩
  intro p py
  let V := Ω ∩ ball y (A*(2*r))
  let D := Ω \ {(p:E)}
  let Γ := canonicalGreenCandidate oΩ κ p
  let u := V.indicator Γ
  let F := fundamentalBoundaryData oΩ p
  let v := harmonicBorelExtension κ (⇑F)
  have oV : IsOpen V := oΩ.inter isOpen_ball
  have far : A*(2*r) < dist (p:E) y := by convert py using 1 <;> ring
  have sV : V ⊆ D := by
    intro z hz
    exact ⟨hz.1,fun e ↦ (not_lt_of_ge far.le) ((mem_singleton_iff.mp e) ▸ hz.2)⟩
  have KF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp KF
  have vs : ContDiffOn ℝ ∞ v Ω := harmonicBorelExtension_smooth oΩ hR sub (Nat.succ_pos d)
    κ rep F.continuous.measurable (norm_nonneg F) F.norm_coe_le_norm
  have gs : ContDiffOn ℝ ∞ Γ D :=
    (show ContDiffOn ℝ ∞ (sourceFundamentalPotential (p:E)) D from
      fun z hz ↦ (sourceFundamentalPotential_contDiffAt (show z ≠ (p:E) from hz.2)).contDiffWithinAt)
      |>.sub (vs.mono diff_subset)
  obtain ⟨gh,gb,_⟩ := canonicalGreenCandidate_dirichlet_properties oΩ bΩ ch hR sub κ rep p
  have gp := canonicalGreenCandidate_positive oΩ bΩ con ch hR sub κ rep p hd
  have e (z : E) (hz : z ∈ V) : u z = Γ z := indicator_of_mem hz _
  have us : ContDiffOn ℝ ∞ u V := (gs.mono sV).congr (fun z hz ↦ e z hz)
  have uh : HarmonicOnNhd u V := by
    intro z hz
    have h : u =ᶠ[𝓝 z] Γ := by
      filter_upwards [oV.mem_nhds hz] with w hw
      exact e w hw
    exact (harmonicAt_congr_nhds h).mpr (gh z (sV hz))
  have nu (z : E) : 0 ≤ u z := by
    by_cases h : z ∈ V
    · rw [e z h]
      exact (gp z (sV h)).le
    · exact le_of_eq (indicator_of_notMem h _).symm
  let B := closedBall y (A*(2*r))
  have posA : 0 < A := by linarith
  have nB : B.Nonempty := ⟨y,mem_closedBall_self (by exact mul_nonneg posA.le (by linarith [hr.1]))⟩
  have Kp (z : E) (hz : z ∈ B) : z ≠ (p:E) := by
    intro h
    exact (not_le.mpr far) (h ▸ hz)
  have co : ContinuousOn (sourceFundamentalPotential (p:E)) B :=
    fun z hz ↦ (sourceFundamentalPotential_contDiffAt (Kp z hz)).continuousAt.continuousWithinAt
  obtain ⟨z,zB,m⟩ := (isCompact_closedBall y (A*(2*r))).exists_isMaxOn nB co.abs
  let U := |sourceFundamentalPotential (p:E) z|+‖F‖
  have U0 : 0 ≤ U := by dsimp [U]; positivity
  have UΓ (q : E) (hq : q ∈ V) : ‖Γ q‖ ≤ U := by
    have hqB : q ∈ B := ball_subset_closedBall hq.2
    have M : |sourceFundamentalPotential (p:E) q| ≤ |sourceFundamentalPotential (p:E) z| := m hqB
    have vb : ‖v q‖ ≤ ‖F‖ := by
      rw [show v q = ∫ t, F t ∂κ ⟨q,hq.1⟩ from dif_pos hq.1]
      simpa [measureReal_def] using (norm_integral_le_of_norm_le_const (μ:=κ ⟨q,hq.1⟩) (ae_of_all _ F.norm_coe_le_norm))
    change ‖sourceFundamentalPotential (p:E) q-v q‖ ≤ _
    exact (norm_sub_le _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using M) vb)
  have Uu (q : E) : ‖u q‖ ≤ U := by
    by_cases hq : q ∈ V
    · rw [e q hq]
      exact UΓ q hq
    · rw [show u q = 0 from indicator_of_notMem hq _ ,norm_zero]
      exact U0
  have Φm : Measurable (sourceFundamentalPotential (p:E)) := by
    unfold sourceFundamentalPotential fundamentalRadialProfile
    split <;> fun_prop
  have gm : Measurable Γ := Φm.sub (harmonicBorelExtension_measurable oΩ κ F.continuous.measurable)
  have um := gm.indicator oV.measurableSet
  have iu : Integrable u ℒ := by
    have I : IntegrableOn u (closedBall 0 R) ℒ := by
      letI : IsFiniteMeasure ((ℒ).restrict (closedBall (0:E) R)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
      exact Integrable.of_bound um.aestronglyMeasurable U (ae_of_all _ Uu)
    have eq : (closedBall (0:E) R).indicator u = u := by
      funext q
      by_cases h : q ∈ closedBall (0:E) R
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h]
        exact (indicator_of_notMem (fun hv : q ∈ V ↦ h (sub hv.1)) _).symm
    rw [← eq]
    exact (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr I
  have ub : ∃ U : ℝ, ∀ z ∈ Ω ∩ ball y (2*(2*r)), u z ≤ U :=
    ⟨U,fun z _ ↦ (Real.le_norm_self _).trans (Uu z)⟩
  have bdy (b : E) (hb : b ∈ frontier Ω) (_ : dist b y < A*(2*r))
      (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ z in 𝓝[V] b, u z ≤ ε := by
    let a (z : E) : Ω := if hz : z ∈ Ω then ⟨z,hz⟩ else p
    have H : (fun z ↦ (a z:E)) =ᶠ[𝓝[V] b] fun z ↦ z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [a,hz.1]
    have T : Tendsto (fun z : E ↦ z) (𝓝[V] b) (𝓝 b) := nhdsWithin_le_nhds
    have gLim : Tendsto Γ (𝓝[V] b) (𝓝 0) :=
      (gb ⟨b,hb⟩ a (T.congr' H.symm)).congr' (H.mono fun z hz ↦ congrArg Γ hz)
    have ulim : Tendsto u (𝓝[V] b) (𝓝 0) := by
      apply gLim.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (e z hz).symm
    have Q : ∀ᶠ z in 𝓝[V] b, u z < ε := ulim (Iio_mem_nhds ε0)
    exact Q.mono fun _ h ↦ h.le
  have xV : x ∈ V := ⟨hx,show dist x y < A*(2*r) by nlinarith [mul_pos (sub_pos.mpr A2) hr.1]⟩
  have M : 0 ≤ L*Γ x := by rw [← e x xV]; exact mul_nonneg L0.le (nu x)
  have bb (z : E) (hz : z ∈ Ω ∩ closedBall y (2*r)) : |Γ z| ≤ L*Γ x := by
    have zV : z ∈ V := ⟨hz.1,show dist z y < A*(2*r) by
      have b : dist z y ≤ 2*r := hz.2
      nlinarith [mul_pos (sub_pos.mpr A2) hr.1]⟩
    have z0 : 0 ≤ Γ z := (gp z (sV zV)).le
    rw [abs_of_nonneg z0,← e z zV,← e x xV]
    exact car us uh iu nu ub bdy z hz.1 hz.2
  have h := canonical_cap_mass_le_Green_sup_bound oΩ hR sub κ rep hd p y hr.1 M
    (by nlinarith [mul_pos (sub_pos.mpr A2) hr.1]) bb
  have eA : c⁻¹ * (L*Γ x*r^(d+1-2)*T) = (c⁻¹*L*T*r^(d+1-2))*Γ x := by ring
  have pos : 0 ≤ c⁻¹*L*r^(d+1-2)*Γ x := by
    have H : 0 ≤ Γ x := (gp x (sV xV)).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr c0.le) L0.le) (pow_nonneg hr.1.le _)) H
  apply h.trans
  change c⁻¹ * (L*Γ x*r^(d+1-2)*T) ≤ (c⁻¹*L*(T+1)*r^(d+1-2))*Γ x
  rw [eA]
  calc
    _ = (c⁻¹*L*r^(d+1-2)*Γ x)*T := by ring
    _ ≤ (c⁻¹*L*r^(d+1-2)*Γ x)*(T+1) := mul_le_mul_of_nonneg_left (by linarith) pos
    _ = _ := by ring

#print axioms canonicalGreenCandidate_cap_lower_with_witness
end
end WassersteinHarmonicMapUniqueness
