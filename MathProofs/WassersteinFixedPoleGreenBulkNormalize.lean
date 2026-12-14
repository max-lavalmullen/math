import MathProofs.WassersteinCanonicalHarmonicDoubling
import MathProofs.WassersteinDepthWitnessGreenLower

/-! Uniform fixed-pole Green supremum on small boundary balls,
expressed in terms of the harmonic mass of the same closed cap. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1900000 in
theorem canonicalGreenCandidate_carleson_with_depth {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty) (con : IsPreconnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) :
    ∃ L > (0:ℝ), ∃ A > 2, ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∃ x : Ω, dist (x:E) y ≤ r/4 ∧ ∀ p : Ω, A*r < dist (p:E) y →
        ∀ z ∈ Ω, dist z y ≤ r →
          canonicalGreenCandidate oΩ κ p z ≤ L*canonicalGreenCandidate oΩ κ p x := by
  classical
  obtain ⟨L,L0,A,A2,θ,θ0,S,S0,C⟩ := bounded_rigid_boundary_carleson_with_witness oΩ bΩ ne ch hd
  refine ⟨L,L0,A,A2,S,S0,?_⟩
  intro y hy r hr
  obtain ⟨x,hx,xy,xd,car⟩ := C y hy r hr
  refine ⟨⟨x,hx⟩,xy,?_⟩
  intro p py
  let V := Ω ∩ ball y (A*r)
  let D := Ω \ {(p:E)}
  let Γ := canonicalGreenCandidate oΩ κ p
  let u := V.indicator Γ
  let F := fundamentalBoundaryData oΩ p
  let v := harmonicBorelExtension κ (⇑F)
  have oV : IsOpen V := oΩ.inter isOpen_ball
  have far : A*r < dist (p:E) y := py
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
  let B := closedBall y (A*r)
  have posA : 0 < A := by linarith
  have nB : B.Nonempty := ⟨y,mem_closedBall_self (by exact mul_nonneg posA.le (by linarith [hr.1]))⟩
  have Kp (z : E) (hz : z ∈ B) : z ≠ (p:E) := by
    intro h
    exact (not_le.mpr far) (h ▸ hz)
  have co : ContinuousOn (sourceFundamentalPotential (p:E)) B :=
    fun z hz ↦ (sourceFundamentalPotential_contDiffAt (Kp z hz)).continuousAt.continuousWithinAt
  obtain ⟨z,zB,m⟩ := (isCompact_closedBall y (A*r)).exists_isMaxOn nB co.abs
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
  have ub : ∃ U : ℝ, ∀ z ∈ Ω ∩ ball y (2*r), u z ≤ U :=
    ⟨U,fun z _ ↦ (Real.le_norm_self _).trans (Uu z)⟩
  have bdy (b : E) (hb : b ∈ frontier Ω) (_ : dist b y < A*r)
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
  have xV : x ∈ V := ⟨hx,show dist x y < A*r by nlinarith [mul_pos (sub_pos.mpr A2) hr.1]⟩
  intro z hz zy
  have zV : z ∈ V := ⟨hz,show dist z y < A*r by
    nlinarith only [zy,mul_pos (show 0 < A-1 by linarith) hr.1]⟩
  have J := car us uh iu nu ub bdy z hz zy
  rwa [e z zV, e x xV] at J

theorem closed_cap_doubling_iterate {μ : Measure E} [IsFiniteMeasure μ]
    {y : E} {K R r : ℝ} (K0 : 0 ≤ K) (r0 : 0 < r)
    (h : ∀ s ∈ Ioo (0:ℝ) R, μ.real (closedBall y (2*s)) ≤ K*μ.real (closedBall y s)) :
    ∀ n : ℕ, (2:ℝ)^n*r < R →
      μ.real (closedBall y ((2:ℝ)^n*r)) ≤ K^n*μ.real (closedBall y r) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n IH =>
    intro nd
    have q0 : 0 < (2:ℝ)^n*r := mul_pos (by positivity) r0
    have e : (2:ℝ)^(n+1)*r = 2*((2:ℝ)^n*r) := by rw [pow_succ]; ring
    have lt : (2:ℝ)^n*r < R := by rw [e] at nd; linarith only [nd,q0]
    rw [e]
    calc
      _ ≤ K*μ.real (closedBall y ((2:ℝ)^n*r)) := h _ ⟨q0,lt⟩
      _ ≤ K*(K^n*μ.real (closedBall y r)) := mul_le_mul_of_nonneg_left (IH lt) K0
      _ = _ := by rw [pow_succ]; ring

set_option maxHeartbeats 1650000 in
theorem fixed_pole_Green_sup_le_same_closed_cap {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (con : IsPreconnected Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) :
    ∃ M > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ z ∈ Ω ∩ closedBall y r,
        canonicalGreenCandidate oΩ κ p z ≤
          M*r^(2-((d+1:ℕ):ℝ))*(ambientHarmonicFiber κ p).real (closedBall y r) := by
  letI := ambientHarmonicFiber_probability κ p
  obtain ⟨L,L0,A,A2,rL,rL0,car⟩ :=
    canonicalGreenCandidate_carleson_with_depth oΩ bΩ ne con ch R0 sub κ rep hd
  obtain ⟨U,U0,rU,rU0,up⟩ := canonicalGreenCandidate_cap_upper_all_dimensions oΩ bΩ ch R0 sub κ rep hd
  obtain ⟨K,K0,rK,rK0,dbl⟩ := fixed_pole_closed_cap_doubling oΩ bΩ ne con ch R0 sub κ rep hd p
  obtain ⟨δ,δ0,ballp⟩ := isOpen_iff.mp oΩ (p:E) p.property
  have A0 : 0 < A := by linarith
  let r₀ := min (min rL rU) (min (δ/A) (rK/32))
  have r0 : 0 < r₀ := lt_min (lt_min rL0 rU0) (lt_min (div_pos δ0 A0) (by positivity))
  refine ⟨L*U*K^5,by positivity,r₀,r0,?_⟩
  intro y hy r hr z hz
  have rL' := hr.2.trans_le ((min_le_left (min rL rU) (min (δ/A) (rK/32))).trans (min_le_left rL rU))
  have rU' := hr.2.trans_le ((min_le_left (min rL rU) (min (δ/A) (rK/32))).trans (min_le_right rL rU))
  have rδ := hr.2.trans_le ((min_le_right (min rL rU) (min (δ/A) (rK/32))).trans (min_le_left (δ/A) (rK/32)))
  have rK' := hr.2.trans_le ((min_le_right (min rL rU) (min (δ/A) (rK/32))).trans (min_le_right (δ/A) (rK/32)))
  have yd : δ ≤ dist (p:E) y := by
    by_contra! h
    exact (oΩ.frontier_eq.le hy).2 (ballp (show dist y (p:E) < δ by rwa [dist_comm]))
  have far : A*r < dist (p:E) y := by
    have h := (lt_div_iff₀ A0).mp rδ
    rw [mul_comm] at h
    exact h.trans_le yd
  obtain ⟨a,ay,H⟩ := car y hy r ⟨hr.1,rL'⟩
  have ua := up y hy r ⟨hr.1,rU'⟩ p a
    ((show r < A*r by nlinarith only [mul_pos (show 0 < A-1 by linarith) hr.1]).trans far)
    (ay.trans (by linarith [hr.1]))
  have q : (2:ℝ)^5*r < rK := by norm_num; linarith
  have B := closed_cap_doubling_iterate K0.le hr.1 (dbl y hy) 5 q
  norm_num only [show (2:ℝ)^5=32 by norm_num] at B
  calc
    _ ≤ L*canonicalGreenCandidate oΩ κ p a := H p far z hz.1 hz.2
    _ ≤ L*(U*r^(2-((d+1:ℕ):ℝ))*(ambientHarmonicFiber κ p).real (closedBall y (32*r))) :=
      mul_le_mul_of_nonneg_left ua L0.le
    _ ≤ L*(U*r^(2-((d+1:ℕ):ℝ))*(K^5*(ambientHarmonicFiber κ p).real (closedBall y r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B (mul_nonneg U0.le (Real.rpow_nonneg hr.1.le _))) L0.le
    _ = _ := by ring

#print axioms canonicalGreenCandidate_carleson_with_depth
#print axioms fixed_pole_Green_sup_le_same_closed_cap
end
end WassersteinHarmonicMapUniqueness
