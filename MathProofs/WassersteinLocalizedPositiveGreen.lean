import MathProofs.WassersteinGreenSymmetry
import MathProofs.WassersteinGreenPositive

/-! A positive Green function, restricted to a cap separated from its
pole, may be used in the localized Harnack theorem. The auxiliary
extension is zero outside the cap and is globally integrable. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 2000000 in
theorem canonicalGreenCandidate_localized_positive_radial_mean {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (con : IsPreconnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) (y : E) {s : ℝ} (hs : 0 < s)
    (sep : s < dist (p:E) y) :
    ∃ u : E → ℝ, EqOn u (canonicalGreenCandidate oΩ κ p) (Ω ∩ ball y s) ∧
      HasInteriorRadialMean (Ω ∩ ball y s) u ∧ Integrable u ℒ ∧ ∀ x, 0 ≤ u x := by
  classical
  let V := Ω ∩ ball y s
  let B := closedBall y s
  let Γ := canonicalGreenCandidate oΩ κ p
  let u := V.indicator Γ
  let F := fundamentalBoundaryData oΩ p
  let v := harmonicBorelExtension κ (⇑F)
  have sV : V ⊆ Ω \ {(p:E)} := by
    intro z hz
    exact ⟨hz.1,fun eq ↦ (not_lt_of_ge sep.le) ((mem_singleton_iff.mp eq) ▸ hz.2)⟩
  have oV : IsOpen V := oΩ.inter isOpen_ball
  have gp := canonicalGreenCandidate_positive oΩ bΩ con ch hR sub κ rep p hd
  have e (z : E) (hz : z ∈ V) : u z = Γ z := indicator_of_mem hz _
  have mean : HasInteriorRadialMean V u := by
    have T := canonicalGreenCandidate_radial_mean oΩ hR sub κ rep p
    have TT : HasInteriorRadialMean V Γ := by
      intro x hx r R rx rR S
      exact T x (sV hx) r R rx rR (S.trans sV)
    exact TT.congr (fun z hz ↦ (e z hz).symm)
  have nu (z : E) : 0 ≤ u z := by
    by_cases hz : z ∈ V
    · rw [e z hz]
      exact (gp z (sV hz)).le
    · exact le_of_eq (indicator_of_notMem hz _).symm
  have nB : B.Nonempty := ⟨y,mem_closedBall_self hs.le⟩
  have KP (z : E) (hz : z ∈ B) : z ≠ (p:E) := by
    intro h
    exact (not_le.mpr sep) (h ▸ hz)
  have co : ContinuousOn (sourceFundamentalPotential (p:E)) B :=
    fun z hz ↦ (sourceFundamentalPotential_contDiffAt (KP z hz)).continuousAt.continuousWithinAt
  obtain ⟨z,zB,m⟩ := (isCompact_closedBall y s).exists_isMaxOn nB co.abs
  have KF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp KF
  let L := |sourceFundamentalPotential (p:E) z|+‖F‖
  have L0 : 0 ≤ L := by dsimp [L]; positivity
  have UΓ (q : E) (hq : q ∈ V) : ‖Γ q‖ ≤ L := by
    have qB : q ∈ B := ball_subset_closedBall hq.2
    have M : |sourceFundamentalPotential (p:E) q| ≤ |sourceFundamentalPotential (p:E) z| := m qB
    have vb : ‖v q‖ ≤ ‖F‖ := by
      rw [show v q = ∫ t, F t ∂κ ⟨q,hq.1⟩ from dif_pos hq.1]
      simpa [measureReal_def] using
        (norm_integral_le_of_norm_le_const (μ:=κ ⟨q,hq.1⟩) (ae_of_all _ F.norm_coe_le_norm))
    change ‖sourceFundamentalPotential (p:E) q-v q‖ ≤ _
    exact (norm_sub_le _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using M) vb)
  have Uu (q : E) : ‖u q‖ ≤ L := by
    by_cases hq : q ∈ V
    · rw [e q hq]
      exact UΓ q hq
    · rw [show u q = 0 from indicator_of_notMem hq _,norm_zero]
      exact L0
  have Φm : Measurable (sourceFundamentalPotential (p:E)) := by
    unfold sourceFundamentalPotential fundamentalRadialProfile
    split <;> fun_prop
  have gm : Measurable Γ := Φm.sub (harmonicBorelExtension_measurable oΩ κ F.continuous.measurable)
  have um := gm.indicator oV.measurableSet
  have iu : Integrable u ℒ := by
    have I : IntegrableOn u (closedBall 0 R) ℒ := by
      letI : IsFiniteMeasure ((ℒ).restrict (closedBall (0:E) R)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
      exact Integrable.of_bound um.aestronglyMeasurable L (ae_of_all _ Uu)
    have eq : (closedBall (0:E) R).indicator u = u := by
      funext q
      by_cases h : q ∈ closedBall (0:E) R
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h]
        exact (indicator_of_notMem (fun hv : q ∈ V ↦ h (sub hv.1)) _).symm
    rw [← eq]
    exact (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr I
  exact ⟨u,e,mean,iu,nu⟩

#print axioms canonicalGreenCandidate_localized_positive_radial_mean
end
end WassersteinHarmonicMapUniqueness
