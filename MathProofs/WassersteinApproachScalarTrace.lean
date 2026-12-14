import MathProofs.WassersteinLocalSobolevTrace

/-! An actual inward limit, even for a representative that is only
a.e. equal to the continuous ACL profile, identifies the scalar trace. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness

theorem vertical_inward_limit_eq_trace {P f : ℝ → ℝ} {T a : ℝ} (hT : 0 < T)
    (cp : ContinuousOn P (Icc 0 T))
    (he : f =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 T)] P)
    (hf : Tendsto f (𝓝[Ioc 0 T] 0) (𝓝 a)) : a = P 0 := by
  let S := Ioc (0:ℝ) T ∩ {t | f t = P t}
  have hc : (0:ℝ) ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let r := min T (ε/2)
    have hr : 0 < r := lt_min hT (by positivity)
    have hsub : Ioc (0:ℝ) r ⊆ Ioc 0 T := fun _ h ↦ ⟨h.1,h.2.trans (min_le_left ..)⟩
    have hm : (volume : Measure ℝ).restrict (Ioc 0 r) ≠ 0 := by
      intro heq
      have C := congrArg (fun m : Measure ℝ ↦ m univ) heq
      simp [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at C
      exact (not_le_of_gt hr) C
    haveI : (ae ((volume : Measure ℝ).restrict (Ioc 0 r))).NeBot := ae_neBot.mpr hm
    have H : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 r), t ∈ Ioc 0 r ∧ f t = P t :=
      (ae_restrict_mem measurableSet_Ioc).and (ae_mono (Measure.restrict_mono_set _ hsub) he)
    obtain ⟨t,ht,htf⟩ := H.exists
    exact ⟨t, ⟨hsub ht, htf⟩, by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right ..)) (by linarith)⟩
  haveI : (𝓝[S] (0:ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hc
  have Hf := hf.mono_left (nhdsWithin_mono (0:ℝ) (inter_subset_left : S ⊆ Ioc 0 T))
  have Hp := ((cp 0 ⟨le_rfl,hT.le⟩).mono
    (show S ⊆ Icc 0 T from fun _ h ↦ ⟨h.1.1.le,h.1.2⟩)).tendsto
  have eq : f =ᶠ[𝓝[S] 0] P := eventually_nhdsWithin_of_forall (fun _ h ↦ h.2)
  exact tendsto_nhds_unique Hf (Hp.congr' eq.symm)

theorem ChartStripTrace.eq_ae_of_approach {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {B : Set X} {T : ℝ} (hT : 0 < T)
    {F : X × ℝ → ℝ} {b : Lp ℝ 2 (μ.restrict B)} {b₀ : X → ℝ}
    (tr : ChartStripTrace T F b)
    (approach : ∀ᵐ x ∂μ.restrict B, Tendsto (fun t ↦ F (x,t)) (𝓝[Ioc 0 T] 0) (𝓝 (b₀ x))) :
    (⇑b) =ᵐ[μ.restrict B] b₀ := by
  filter_upwards [tr,approach] with x ⟨P,cp,hp,he⟩ hx
  exact hp.symm.trans (vertical_inward_limit_eq_trace hT cp he hx).symm

#print axioms vertical_inward_limit_eq_trace
#print axioms ChartStripTrace.eq_ae_of_approach
end WassersteinHarmonicMapUniqueness
