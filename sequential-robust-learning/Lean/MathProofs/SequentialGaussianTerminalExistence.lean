import MathProofs.SequentialGaussianRepeated
import MathProofs.SequentialHilbertNested
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! Attainment of the Gaussian terminal minimax rule from nested Hilbert
sublevels. The equivalent standard normal reference is only for the space
of rules; all risk constraints use their original strength marginals. -/
open scoped Topology ENNReal
open Set Filter MeasureTheory ProbabilityTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 800000

private abbrev Ref : Measure ℝ := gaussianReal 0 1
private abbrev Rules := Lp ℝ 2 Ref
private def inHalf (q : Rules) : Prop := ∀ᵐ z ∂Ref, q z ∈ Icc (-(1:ℝ)/2) (1/2)
private def reportClip (v : ℝ) : ℝ := max (-(1:ℝ)/2) (min (1/2) v)
private theorem reportClip_mem (v : ℝ) : reportClip v ∈ Icc (-(1:ℝ)/2) (1/2) := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private theorem reportClip_eq {v : ℝ} (h : v ∈ Icc (-(1:ℝ)/2) (1/2)) : reportClip v = v := by
  unfold reportClip
  rw [min_eq_right h.2,max_eq_right h.1]
private theorem reportClip_continuous : Continuous reportClip := by unfold reportClip; fun_prop
private def reportRep (q : Rules) : ℝ → ℝ := reportClip ∘ (Lp.aestronglyMeasurable q).mk q
private theorem reportRep_adm (q : Rules) : TerminalForecastAdmissible (reportRep q) :=
  ⟨reportClip_continuous.measurable.comp (Lp.aestronglyMeasurable q).stronglyMeasurable_mk.measurable,
    fun z ↦ reportClip_mem _⟩
private theorem ref_dom : (volume : Measure ℝ) ≪ Ref :=
  gaussianReal_absolutelyContinuous' 0 one_ne_zero
private theorem reportRep_clip_ae (q : Rules) : reportRep q =ᵐ[volume] reportClip ∘ q := by
  exact ref_dom.ae_le ((Lp.aestronglyMeasurable q).ae_eq_mk.symm.fun_comp reportClip)
private theorem reportRep_eq_ae {q : Rules} (hq : inHalf q) : reportRep q =ᵐ[volume] q :=
  (reportRep_clip_ae q).trans ((show ∀ᵐ z ∂volume, q z ∈ Icc (-(1:ℝ)/2) (1/2) from ref_dom.ae_le hq).mono fun z h ↦ reportClip_eq h)

private theorem terminal_row_integrable (a : ℝ) {d : ℝ → ℝ} (hd : TerminalForecastAdmissible d) :
    Integrable (fun z ↦ gaussianMarginal a 1 z*(gaussianOracle a 1 z-d z)^2) :=
  weightedSq_row a 1 zero_le_one (f := gaussianOracle a) (g := fun _ ↦ d)
    (oracle_measurable a) (hd.1.comp measurable_snd) (gaussianOracle_bounded a) (fun _ ↦ hd.2)

private theorem terminal_risk_nonneg_le_one (a : ℝ) {d : ℝ → ℝ} (hd : TerminalForecastAdmissible d) :
    gaussianTerminalRisk a d ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun z ↦ mul_nonneg (gaussianMarginal_pos a 1 z).le (sq_nonneg _)),?_⟩
  calc
    gaussianTerminalRisk a d ≤ ∫ z, gaussianMarginal a 1 z := by
      refine integral_mono (terminal_row_integrable a hd) (gaussianMarginal_integrable a 1 zero_le_one) ?_
      intro z
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (square_sub_le_one_of_half (hd.2 z) (gaussianOracle_bounded a 1 z))
        (gaussianMarginal_pos a 1 z).le
    _ = 1 := gaussianMarginal_integral a 1 zero_le_one

private def termSublevel (c : ℝ) : Set Rules :=
  {q | inHalf q ∧ ∀ a ≥ 0, gaussianTerminalRisk a (reportRep q) ≤ c}

private theorem terminal_ae_continuity (a : ℝ) {q : ℕ → Rules} {x : Rules}
    (h : ∀ᵐ z ∂volume, Tendsto (fun n ↦ q n z) atTop (𝓝 (x z))) :
    Tendsto (fun n ↦ gaussianTerminalRisk a (reportRep (q n))) atTop
      (𝓝 (gaussianTerminalRisk a (reportRep x))) := by
  unfold gaussianTerminalRisk
  apply tendsto_integral_filter_of_dominated_convergence (bound := gaussianMarginal a 1)
  · exact Eventually.of_forall fun n ↦ (terminal_row_integrable a (reportRep_adm (q n))).aestronglyMeasurable
  · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianMarginal_pos a 1 z).le (sq_nonneg _))]
      simpa using mul_le_mul_of_nonneg_left
        (square_sub_le_one_of_half (reportClip_mem _) (gaussianOracle_bounded a 1 z))
        (gaussianMarginal_pos a 1 z).le
  · exact gaussianMarginal_integrable a 1 zero_le_one
  · filter_upwards [h, ae_all_iff.2 (fun n ↦ reportRep_clip_ae (q n)), reportRep_clip_ae x] with z hz hN hL
    simp only [Function.comp_apply] at hN hL
    simp_rw [hN,hL]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub
      ((reportClip_continuous.tendsto (x z)).comp hz)).pow 2)

private theorem termSublevel_closed (c : ℝ) : IsClosed (termSublevel c) :=
  IsSeqClosed.isClosed fun q x hq hx ↦ by
    obtain ⟨i,hi,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
    refine ⟨?_,?_⟩
    · filter_upwards [hae,ae_all_iff.2 (fun n ↦ (hq (i n)).1)] with z hz hm
      exact isClosed_Icc.mem_of_tendsto hz (Eventually.of_forall hm)
    · intro a ha
      exact le_of_tendsto (terminal_ae_continuity a (q := q ∘ i) (ref_dom.ae_le hae))
        (Eventually.of_forall fun n ↦ (hq (i n)).2 a ha)

private theorem termSublevel_convex (c : ℝ) : Convex ℝ (termSublevel c) := by
  intro x hx y hy u v hu hv huv
  let q := u • x + v • y
  have hAE : ∀ᵐ z ∂Ref, q z = u*x z + v*y z := by
    filter_upwards [Lp.coeFn_add (u • x) (v • y), Lp.coeFn_smul u x, Lp.coeFn_smul v y] with z h1 h2 h3
    simpa [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h2,h3] using h1
  have hq : inHalf q := by
    filter_upwards [hAE,hx.1,hy.1] with z h hz₁ hz₂
    rw [h]
    exact convex_Icc (-(1:ℝ)/2) (1/2) hz₁ hz₂ hu hv huv
  refine ⟨hq,fun a ha ↦ ?_⟩
  have he : ∀ᵐ z ∂volume, reportRep q z = u*reportRep x z + v*reportRep y z := by
    filter_upwards [ref_dom.ae_le hAE,reportRep_eq_ae hq,reportRep_eq_ae hx.1,reportRep_eq_ae hy.1] with z h1 h2 h3 h4
    exact h2.trans (by simpa only [←h3,←h4] using h1)
  have hC : gaussianTerminalRisk a (reportRep q) ≤
      u*gaussianTerminalRisk a (reportRep x) + v*gaussianTerminalRisk a (reportRep y) := by
    unfold gaussianTerminalRisk
    rw [←integral_const_mul,←integral_const_mul,
      ←integral_add ((terminal_row_integrable a (reportRep_adm x)).const_mul _)
        ((terminal_row_integrable a (reportRep_adm y)).const_mul _)]
    apply integral_mono_ae (terminal_row_integrable a (reportRep_adm q))
      (((terminal_row_integrable a (reportRep_adm x)).const_mul u).add
        ((terminal_row_integrable a (reportRep_adm y)).const_mul v))
    filter_upwards [he] with z hz
    dsimp [Pi.add_def]
    rw [hz]
    let o := gaussianOracle a 1 z
    have h2 : (o-(u*reportRep x z+v*reportRep y z))^2 ≤
        u*(o-reportRep x z)^2+v*(o-reportRep y z)^2 := by
      have hh : (u*(o-reportRep x z)^2+v*(o-reportRep y z)^2) -
          (o-(u*reportRep x z+v*reportRep y z))^2 =
          u*v*(reportRep x z-reportRep y z)^2 := by
        rw [show v = 1-u by linarith]
        ring
      linarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (reportRep x z-reportRep y z))]
    change gaussianMarginal a 1 z * (o-(u*reportRep x z+v*reportRep y z))^2 ≤ _
    have hj := mul_le_mul_of_nonneg_left h2 (gaussianMarginal_pos a 1 z).le
    linear_combination hj
  calc
    _ ≤ u*gaussianTerminalRisk a (reportRep x)+v*gaussianTerminalRisk a (reportRep y) := hC
    _ ≤ u*c+v*c := add_le_add (mul_le_mul_of_nonneg_left (hx.2 a ha) hu)
      (mul_le_mul_of_nonneg_left (hy.2 a ha) hv)
    _ = c := by rw [←add_mul,huv,one_mul]

private theorem rep_from_adm {d : ℝ → ℝ} (hd : TerminalForecastAdmissible d) :
    ∃ q : Rules, inHalf q ∧ reportRep q =ᵐ[volume] d := by
  have h : MemLp d 2 Ref := MemLp.of_bound hd.1.aestronglyMeasurable (1/2)
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨by linarith [(hd.2 z).1],(hd.2 z).2⟩)
  have ha : inHalf (h.toLp d) := h.coeFn_toLp.mono fun z hz ↦ hz.symm ▸ hd.2 z
  exact ⟨h.toLp d,ha,(reportRep_eq_ae ha).trans (ref_dom.ae_le h.coeFn_toLp)⟩

theorem exists_gaussianTerminalMinimax : ∃ d, IsGaussianTerminalMinimax d := by
  let V := gaussianTerminalValue
  let S := (fun d : ℝ → ℝ ↦ sSup ((fun a ↦ gaussianTerminalRisk a d) '' Ici 0))
    '' {d | TerminalForecastAdmissible d}
  have hS : S.Nonempty :=
    ⟨_,⟨(fun _ ↦ 0),⟨measurable_const,fun _ ↦ by norm_num⟩,rfl⟩⟩
  have hU {d : ℝ → ℝ} (hd : TerminalForecastAdmissible d) :
      BddAbove ((fun a ↦ gaussianTerminalRisk a d) '' Ici 0) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,_,rfl⟩
    exact (terminal_risk_nonneg_le_one a hd).2
  have hL : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    exact (terminal_risk_nonneg_le_one 0 hd).1.trans
      (le_csSup (hU hd) (mem_image_of_mem _ (mem_Ici.mpr (le_refl (0:ℝ)))))
  let e (n : ℕ) := 1/((n:ℝ)+1)
  let C (n : ℕ) := termSublevel (V+e n)
  have hC : Antitone C := by
    intro n m hnm q hq
    have he : e m ≤ e n := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1)
      (by exact add_le_add_right (by exact_mod_cast hnm) 1)
    exact ⟨hq.1,fun a ha ↦ (hq.2 a ha).trans (add_le_add_left he V)⟩
  have hp (n : ℕ) : ∃ q ∈ C n, ‖q‖ ≤ (1:ℝ) := by
    have hlt : sInf S < V+e n := lt_add_of_pos_right V (by dsimp [e]; positivity)
    obtain ⟨_,⟨d,hd,rfl⟩,hle⟩ := exists_lt_of_csInf_lt hS hlt
    obtain ⟨q,hq,he⟩ := rep_from_adm hd
    refine ⟨q,⟨hq,fun a ha ↦ ?_⟩,?_⟩
    · have H : gaussianTerminalRisk a (reportRep q) = gaussianTerminalRisk a d := by
        apply integral_congr_ae
        filter_upwards [he] with z hz
        rw [hz]
      exact H.le.trans ((le_csSup (hU hd) (mem_image_of_mem _ ha)).trans hle.le)
    · have hn := Lp.norm_le_of_ae_bound (f := q) (C := (1:ℝ)/2) (by norm_num)
        (hq.mono (fun z hz ↦ by
          rw [Real.norm_eq_abs,abs_le]
          exact ⟨by linarith [hz.1],hz.2⟩))
      have hm : measureUnivNNReal Ref = 1 := by simp [measureUnivNNReal]
      exact (show ‖q‖ ≤ (1:ℝ)/2 by simpa [hm] using hn).trans (by norm_num)
  obtain ⟨q,hq⟩ := hilbert_nested_closed_convex hC (fun n ↦ termSublevel_closed _)
    (fun n ↦ termSublevel_convex _) hp
  let d := reportRep q
  have hd := reportRep_adm q
  refine ⟨d,hd,le_antisymm ?_ (csInf_le hL (mem_image_of_mem _ hd))⟩
  refine csSup_le ⟨_,mem_image_of_mem _ (mem_Ici.mpr (le_refl (0:ℝ)))⟩ ?_
  rintro _ ⟨a,ha,rfl⟩
  have hlim : Tendsto (fun n ↦ V+e n) atTop (𝓝 V) := by
    simpa [e] using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hq n).2 a ha)

#print axioms exists_gaussianTerminalMinimax

end
end MathProofs.SequentialRobustLearning
