import MathProofs.WassersteinRellichGraphFlux
import MathProofs.WassersteinLocalClassicalGradient
import MathProofs.WassersteinPositiveTruncationLimit

/-! Divergence on a positive flat half-space by strictly interior cuts.
No classical extension through the boundary is imposed. -/
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "ν" => (volume : Measure P)
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

theorem productFluxDivergence_congr_nhds {F G : P → P} {z : P}
    (eq : F =ᶠ[𝓝 z] G) : productFluxDivergence F z = productFluxDivergence G z := by
  unfold productFluxDivergence
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun D : P →L[ℝ] ℝ => D (e j,0))
      ((eq.fun_comp (fun y : P => inner ℝ y.1 (e j))).fderiv_eq)
  · exact congrArg (fun D : P →L[ℝ] ℝ => D (0,1)) (eq.fun_comp Prod.snd).fderiv_eq

theorem productFluxDivergence_translate {F : P → P} (fs : ContDiff ℝ 1 F) (a z : P) :
    productFluxDivergence (fun y => F (y+a)) z = productFluxDivergence F (z+a) := by
  let S (y : P) := y+a
  have H (u : P → ℝ) (ud : DifferentiableAt ℝ u (S z)) :
      fderiv ℝ (u ∘ S) z = fderiv ℝ u (S z) := by
    have hs : HasFDerivAt S (ContinuousLinearMap.id ℝ P) z :=
      (hasFDerivAt_id z).add_const a
    rw [fderiv_comp z ud hs.differentiableAt,hs.fderiv,ContinuousLinearMap.comp_id]
  unfold productFluxDivergence
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    let u (x : P) := inner ℝ (F x).1 (e j)
    change fderiv ℝ (u ∘ S) z (e j,0) = fderiv ℝ u (S z) (e j,0)
    exact congrArg (fun D : P →L[ℝ] ℝ => D (e j,0)) (H u
      ((fs.differentiable le_rfl (S z)).fst.inner ℝ (differentiableAt_const (e j))))
  · let u (x : P) := (F x).2
    change fderiv ℝ (u ∘ S) z (0,1) = fderiv ℝ u (S z) (0,1)
    exact congrArg (fun D : P →L[ℝ] ℝ => D (0,1)) (H u (fs.differentiable le_rfl (S z)).snd)

def positiveCutoff (s : ℝ) (z : P) : ℝ :=
  Real.smoothTransition ((2/s)*(z.2-s/2))

theorem positiveCutoff_smooth (s : ℝ) : ContDiff ℝ 1 (positiveCutoff (d:=d) s) := by
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_snd.sub contDiff_const))

theorem positiveCutoff_zero {s : ℝ} (s0 : 0 < s) (z : P) (hz : z.2 ≤ s/2) :
    positiveCutoff s z = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (by norm_num) s0.le) (sub_nonpos.mpr hz))

theorem positiveCutoff_one {s : ℝ} (s0 : 0 < s) (z : P) (hz : s ≤ z.2) :
    positiveCutoff s z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have e0 : 2/s*(s-s/2)=1 := by field_simp; ring
  calc
    1 = 2/s*(s-s/2) := e0.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hz _) (div_nonneg (by norm_num) s0.le)

def positiveCutField (s : ℝ) (F : P → P) (z : P) : P := positiveCutoff s z • F z

theorem positiveCutField_support {s : ℝ} (s0 : 0 < s) (F : P → P) :
    tsupport (positiveCutField s F) ⊆ {z : P | 0 < z.2} := by
  have k : tsupport (positiveCutField s F) ⊆ {z : P | s/2 ≤ z.2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const continuous_snd)
    intro z hz
    by_contra hn
    apply hz
    change positiveCutoff s z • F z = 0
    rw [positiveCutoff_zero s0 z (le_of_lt (lt_of_not_ge hn)),zero_smul]
  exact k.trans fun z hz => (half_pos s0).trans_le hz

set_option maxHeartbeats 1600000 in
theorem smooth_cut_field_agrees_at_and_above {F : P → P}
    (fs : ContDiffOn ℝ 1 F {z : P | 0 < z.2}) (fc : HasCompactSupport F)
    {s : ℝ} (s0 : 0 < s) :
    ∃ K : P → P, ContDiff ℝ 1 K ∧ HasCompactSupport K ∧ ∀ z, s ≤ z.2 → K z = F z := by
  let O : Set P := {z | 0 < z.2}
  have oO : IsOpen O := isOpen_lt continuous_const continuous_snd
  have χ : ContDiffOn ℝ 1 (positiveCutoff (d := d) s) O := (positiveCutoff_smooth s).contDiffOn
  have cc : ContDiffOn ℝ 1 (positiveCutField s F) O := by
    unfold positiveCutField
    exact χ.smul fs
  have co : ContDiff ℝ 1 (positiveCutField s F) :=
    contDiff_of_open_of_tsupport oO cc (positiveCutField_support s0 F)
  have pc : HasCompactSupport (positiveCutField s F) :=
    fc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_right (positiveCutoff s) F)
  refine ⟨positiveCutField s F,co,pc,?_⟩
  intro z hz
  change positiveCutoff s z • F z = F z
  rw [positiveCutoff_one s0 z hz,one_smul]

set_option maxHeartbeats 1800000 in
theorem flat_truncated_flux {F : P → P}
    (fs : ContDiffOn ℝ 1 F {z : P | 0 < z.2}) (fc : HasCompactSupport F)
    {s : ℝ} (s0 : 0 < s) :
    ∫ z in {z : P | s < z.2}, productFluxDivergence F z ∂ν =
      -(∫ x : X, (F (x,s)).2) := by
  obtain ⟨K,Ks,Kc,hK⟩ := smooth_cut_field_agrees_at_and_above fs fc s0
  let a : P := (0,s)
  let S (z : P) := z+a
  let T := Homeomorph.addRight a
  let U : Set P := {z | s < z.2}
  let V : Set P := (univ : Set X) ×ˢ Ioi (0:ℝ)
  have mU : MeasurableSet U := measurableSet_lt measurable_const measurable_snd
  have mV : MeasurableSet V := MeasurableSet.univ.prod measurableSet_Ioi
  have H := flat_halfspace_product_flux_integral (K ∘ S)
    (Ks.comp (contDiff_id.add contDiff_const)) (Kc.comp_homeomorph T)
  change (∫ z in V, productFluxDivergence (K ∘ S) z ∂ν) = _ at H
  have J : (∫ z in V, productFluxDivergence (K ∘ S) z ∂ν) =
      ∫ z in U, productFluxDivergence K z ∂ν := by
    rw [← integral_indicator mV,← integral_indicator mU]
    calc
      _ = ∫ z : P, U.indicator (productFluxDivergence K) (S z) ∂ν := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        change V.indicator (productFluxDivergence (K ∘ S)) z =
          U.indicator (productFluxDivergence K) (S z)
        have h : z ∈ V ↔ S z ∈ U := by
          change (z.1 ∈ (univ : Set X) ∧ 0 < z.2) ↔ s < z.2+s
          simp
        by_cases m : z ∈ V
        · rw [indicator_of_mem m,indicator_of_mem (h.mp m)]
          exact productFluxDivergence_translate Ks a z
        · rw [indicator_of_notMem m,indicator_of_notMem (mt h.mpr m)]
      _ = _ := by
        have pm : MeasurePreserving S ν ν := by
          have hS : S = (fun z : P => (z.1,z.2+s)) := by
            funext z
            exact Prod.ext (by change z.1+0 = z.1; rw [add_zero]) rfl
          rw [hS]
          exact graphShear_measurePreserving (volume : Measure X) (g := fun _ => s) measurable_const
        exact pm.integral_comp T.toMeasurableEquiv.measurableEmbedding (U.indicator (productFluxDivergence K))
  have eF : (∫ z in U, productFluxDivergence F z ∂ν) = ∫ z in U, productFluxDivergence K z ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem mU] with z hz
    apply productFluxDivergence_congr_nhds
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with y hy
    exact (hK y (le_of_lt hy)).symm
  rw [eF,← J,H]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (K ((x,0)+a)).2 = (F (x,s)).2
  rw [show ((x,0):P)+a = (x,s) by simp [a],hK (x,s) le_rfl]

theorem flat_flux_one_sided_boundary_limit {F : P → P}
    (fs : ContDiffOn ℝ 1 F {z : P | 0 < z.2}) (fc : HasCompactSupport F)
    (fi : IntegrableOn (productFluxDivergence F) {z : P | 0 < z.2} ν)
    {a : ℝ} (b : Tendsto (fun t : ℝ => ∫ x : X, (F (x,t)).2) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    ∫ z in {z : P | 0 < z.2}, productFluxDivergence F z ∂ν = -a := by
  have H := positive_truncation_integral_tendsto measurable_snd fi
  have ev : (fun t : ℝ => -(∫ x : X, (F (x,t)).2)) =ᶠ[𝓝[>] (0:ℝ)]
    (fun t => ∫ z in {z : P | t < z.2}, productFluxDivergence F z ∂ν) := by
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact ht.mono fun t h => (flat_truncated_flux fs fc h).symm
  exact tendsto_nhds_unique H (b.neg.congr' ev)

#print axioms flat_truncated_flux
#print axioms flat_flux_one_sided_boundary_limit
end
end WassersteinHarmonicMapUniqueness
