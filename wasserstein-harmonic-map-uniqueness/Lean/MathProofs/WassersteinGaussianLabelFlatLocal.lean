import MathProofs.WassersteinGaussianLabelLogSlabs
import MathProofs.WassersteinGaussianLabelTestLimit

/-! The completed local zero-gradient consequence of the logarithmic
defect estimate for the true, unsmoothed Radon–Nikodym label statistic. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal BigOperators Interval Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem realHeatSourceLabelStatistic_eq {d q : ℕ} (μ ν : Kernel (Coord d) (Coord q))
    [IsMarkovKernel μ] [IsMarkovKernel ν] (x : Coord d) {t : ℝ} (ht : 0 < t) :
    realHeatLabelStatistic (μ x) (ν x) t =
      gaussianSourceLabelStatistic (s:=Real.toNNReal t) (Real.toNNReal_pos.mpr ht).ne' μ ν x := by
  unfold realHeatLabelStatistic gaussianSourceLabelStatistic
  simp_rw [realHeatDensity_eq_observation (μ x) ht,realHeatDensity_eq_observation (equalMixture (μ x) (ν x)) ht]

theorem rawSourceLabelStatistic_weakCoordinateZero_local {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hK : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    [IsFiniteMeasure (phaseMeasure Ω μ)] [IsFiniteMeasure (phaseMeasure Ω (equalKernel μ ν))]
    {S : Set (Coord q)} (hn : S.Nonempty) (hS : IsCompact S) (cS : Convex ℝ S)
    (cM : ∀ x, equalKernel μ ν x Sᶜ = 0) (cμ : ∀ x, μ x Sᶜ = 0)
    (hMin : InteriorKineticMinimum Ω S (equalKernel μ ν))
    {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω μ v) (hm : AdmissibleVelocity Ω (equalKernel μ ν) v)
    (hvMin : kineticAction Ω (equalKernel μ ν) v = dirichletEnergy Ω (equalKernel μ ν))
    (mv : ∀ i, Measurable (v i)) (i : Fin d) :
    weakDirectionalDerivative volume U (Pi.single i 1)
      (rawSourceLabelStatistic μ ν) (fun _ ↦ 0) := by
  let V := (volume : Measure (Coord d)).restrict U
  have Uf : volume U ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have UΩ := subset_closure.trans hUΩ
  have mc : Continuous (heatNormSq (q:=q)) :=
    continuous_finset_sum _ fun j _ ↦ (continuous_apply j).pow 2
  obtain ⟨r,hr⟩ := hS.bddAbove_image mc.continuousOn
  let R := max r 0
  have R0 : 0 ≤ R := le_max_right _ _
  have rs (y : Coord q) (hy : y∈S) : heatNormSq y ≤ R :=
    (hr (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  have hμ : ∀ᵐ x ∂V, ∀ᵐ y ∂μ x, heatNormSq y ≤ R :=
    Eventually.of_forall fun x ↦ (ae_iff.mpr (cμ x)).mono rs
  have hM : ∀ᵐ x ∂V, ∀ᵐ y ∂equalMixture (μ x) (ν x), heatNormSq y ≤ R :=
    Eventually.of_forall fun x ↦ by
      rw [← equalKernel_apply]
      exact (ae_iff.mpr (cM x)).mono rs
  let D (p : Coord d × ℝ) := realHeatLabelDissipationQuotient μ ν p.1 p.2
  let K (p : Coord d × ℝ) := realHeatSourceKinetic (equalKernel μ ν) (v i) p.1 p.2
  let g (p : Coord d × ℝ) := realHeatSourceLabelPairing μ ν (v i) p.1 p.2
  obtain ⟨C,C0,kin⟩ := realHeatSourceKinetic_local_log_bound hΩ hU hK hUΩ hn hS cS cM hMin hm hvMin mv i
  have sD : Summable (fun n ↦ ∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n, ∫ x,D (x,t) ∂V) := by
    obtain ⟨_,W⟩ := realHeatLabelDissipation_dyadic_paper_summable μ ν U hU.measurableSet Uf R0 hμ hM
    convert W using 1
    funext n
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (dyadicHeatTime_succ_le n)] at ht
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      realHeatLabelDissipationQuotient_agrees μ ν x ((dyadicHeatTime_pos (n+1)).trans_le ht.1))
  intro ψ hψ pc ps
  let ψ' (x : Coord d) := fderiv ℝ ψ x (Pi.single i 1)
  have mψ' : Continuous ψ' :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have cψ' : HasCompactSupport ψ' := by
    change HasCompactSupport ((fun A : Coord d →L[ℝ] ℝ ↦ A (Pi.single i 1)) ∘ fderiv ℝ ψ)
    exact (pc.fderiv ℝ).comp_left (g:=fun A : Coord d →L[ℝ] ℝ ↦ A (Pi.single i 1)) (by simp)
  have pb (x : Coord d) (hx : x∉U) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz ↦ hx (ps hz))
  have pd (x : Coord d) (hx : x∉U) : ψ' x = 0 := by
    dsimp only [ψ']
    rw [fderiv_of_notMem_tsupport ℝ (fun hz ↦ hx (ps hz)),ContinuousLinearMap.zero_apply]
  obtain ⟨b,bg⟩ := pc.isCompact.bddAbove_image hψ.continuous.abs.continuousOn
  obtain ⟨b',bg'⟩ := cψ'.isCompact.bddAbove_image mψ'.abs.continuousOn
  have Bb (x : Coord d) : |ψ x| ≤ max b 0 := by
    by_cases hx : x ∈ tsupport ψ
    · exact (bg (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]; exact le_max_right _ _
  have Bb' (x : Coord d) : |ψ' x| ≤ max b' 0 := by
    by_cases hx : x ∈ tsupport ψ'
    · exact (bg' (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]; exact le_max_right _ _
  let A (t : ℝ) := ∫ x, g (x,t)*ψ x ∂V
  let L := -(∫ x, rawSourceLabelStatistic μ ν x*ψ' x ∂V)
  have Aeq (t : ℝ) (ht : 0 < t) :
      A t = -(∫ x,realHeatLabelStatistic (μ x) (ν x) t*ψ' x ∂V) := by
    let s := Real.toNNReal t
    have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
    have F := gaussianSourceLabelStatistic_weakRenorm hΩ.measurableSet hU UΩ hK hm hv hS
      (Eventually.of_forall cM) (Eventually.of_forall cμ) R0 rs hs i (mv i) ψ hψ pc ps
    change (∫ x, gaussianSourceLabelStatistic hs μ ν x*ψ' x) =
      -(∫ x,gaussianSourceLabelFluxPairing hs μ ν v i x*ψ x) at F
    simp_rw [A,g,realHeatSourceLabelPairing_agrees μ ν v i _ ht,realHeatSourceLabelStatistic_eq μ ν _ ht]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [pb x hx,mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [pd x hx,mul_zero]), F,neg_neg]
  have ev : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have AL : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 L) :=
    ((realHeatLabelStatistic_test_limit μ ν U Uf mψ'.measurable (le_max_right b' 0) Bb').neg).congr'
      (ev.mono fun t ht ↦ (Aeq t ht).symm)
  have Sl (n : ℕ) := realHeatLabelSlab_factors UΩ Uf μ ν hv hm hM i (mv i)
    (b:=dyadicHeatTime n) (dyadicHeatTime_pos (n+1))
  have zero : L = 0 :=
    dyadic_spaceTime_weak_test_zero (le_max_right b 0) C0 hψ.continuous.measurable Bb
      (realHeatSourceLabelPairing_measurable μ ν (mv i)) (fun n ↦ (Sl n).1) (fun n ↦ (Sl n).2.1)
      (fun n ↦ (Sl n).2.2) (fun n t ht ↦ kin t ((dyadicHeatTime_pos (n+1)).trans_le ht.1)) sD AL
  have z := neg_eq_zero.mp zero
  change (∫ x,rawSourceLabelStatistic μ ν x*ψ' x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U)
    (fun x hx ↦ by rw [pd x hx,mul_zero])]
  simpa only [zero_mul,integral_zero,neg_zero] using z

#print axioms rawSourceLabelStatistic_weakCoordinateZero_local
end
end WassersteinHarmonicMapUniqueness
