import MathProofs.WassersteinApproachScalarTrace
import MathProofs.WassersteinZeroTraceStrip

/-! Weak scalar states with zero actual inward limit have little-o strip
energy on each Lipschitz plaque, with the original weak gradient. -/
open MeasureTheory MeasureTheory.Measure Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem weak_zero_approach_strip_energy {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B)
    {T : ℝ} (hT : 0 < T)
    (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 T, A (x,t+g x) ∈ Ω)
    (zero : ∀ᵐ x ∂μ.restrict B, Tendsto (fun t ↦ f (A (x,t+g x))) (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
    (∀ s, 0 ≤ s → s ≤ T →
      (∫ z in B ×ˢ Ioc 0 s, (f (H z))^2 ∂ν) ≤
        s^2 * (∫ z in B ×ˢ Ioc 0 s, (directionGrad G e (H z))^2 ∂ν)) ∧
    (∀ {s : ℕ → ℝ}, (∀ n, 0 < s n) → (∀ n, s n ≤ T) → Antitone s →
      Tendsto s atTop (𝓝 0) →
      Tendsto (fun n ↦ (∫ z in B ×ˢ Ioc 0 (s n), (f (H z))^2 ∂ν) / (s n)^2) atTop (𝓝 0)) := by
  let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  obtain ⟨a, af, ag⟩ := bounded_lipschitz_global_weak_extension oΩ bΩ ch mf mg weak
  obtain ⟨b,R,_⟩ := ambient_graph_chart_trace a hA line hg hB
  have pull {Q : E → Prop} (p : ∀ᵐ y ∂(ℒ).restrict Ω, Q y) :
      ∀ᵐ x ∂μ.restrict B, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), Q (H (x,t)) := by
    have W : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 T), Q (H z) := by
      apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
      filter_upwards [hH.quasiMeasurePreserving.ae ((ae_restrict_iff' oΩ.measurableSet).1 p)]
        with z hz hz'
      exact hz (inside z.1 hz'.1 z.2 hz'.2)
    rw [← Measure.prod_restrict] at W
    exact ae_ae_of_ae_prod W
  have j : Ioc (0:ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1.le
  have i : Icc (0:ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1
  have tr : ChartStripTrace T (f ∘ H) b := by
    filter_upwards [R,pull af] with x h eq
    let P (s : ℝ) := b x + (∫ t in 0..s, inner ℝ (a.val.2 (H (x,t))) e)
    refine ⟨P,h.1.mono i,h.2.1,?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono_set _ j) h.2.2,eq] with t ht ht'
    exact ht'.symm.trans ht
  have zb := tr.eq_ae_of_approach hT zero
  let L : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) e
  have LE (y : E) : L y = inner ℝ y e :=
    InnerProductSpace.toDual_apply.trans (real_inner_comm _ _)
  have mG : MemLp (directionGrad G e ∘ H) 2 ν := by
    have m := (L.comp_memLp' mg).comp_measurePreserving hH
    simpa only [Function.comp_def, LE, directionGrad] using m
  have bounds (s : ℝ) (s₀ : 0 ≤ s) (st : s ≤ T) :
      (∫ z in B ×ˢ Ioc 0 s, (f (H z))^2 ∂ν) ≤
        s^2 * (∫ z in B ×ˢ Ioc 0 s, (directionGrad G e (H z))^2 ∂ν) := by
    apply vertical_strip_product_zero_bound_acl s₀ (mf.comp_measurePreserving hH) mG
    have ss : Ioc (0:ℝ) s ⊆ Ioc 0 T := fun _ h ↦ ⟨h.1,h.2.trans st⟩
    filter_upwards [R,pull af,pull ag,zb] with x h eqf eqg bx
    filter_upwards [ae_mono (Measure.restrict_mono_set _ (ss.trans j)) h.2.2,
      ae_mono (Measure.restrict_mono_set _ ss) eqf, ae_restrict_mem (μ:=volume)
        (measurableSet_Ioc : MeasurableSet (Ioc 0 s))] with t hP hf ht
    change f (H (x,t)) = ∫ u in 0..t, directionGrad G e (H (x,u))
    rw [← hf,hP,bx,zero_add]
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    apply integral_congr_ae
    have htT : Ioc (0:ℝ) t ⊆ Ioc 0 T := fun _ h ↦ ss ⟨h.1,h.2.trans ht.2⟩
    have eqg' : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 t),
        a.val.2 (H (x,u)) = G (H (x,u)) :=
      ae_mono (Measure.restrict_mono_set _ htT) eqg
    exact eqg'.mono (fun _ h ↦ congrArg (fun v : E ↦ inner ℝ v e) h)
  exact ⟨bounds,fun p le a l ↦ vertical_strip_normalized_energy_vanishes hB p a l mG
    (fun n ↦ bounds _ (p n).le (le n))⟩

theorem weak_zero_representative_strip_energy {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B)
    {T : ℝ} (hT : 0 < T)
    (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 T, A (x,t+g x) ∈ Ω)
    (zero : ∀ᵐ x ∂μ.restrict B, ∃ p : ℝ → ℝ,
      p =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 T)] (fun t ↦ f (A (x,t+g x))) ∧
      Tendsto p (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
    (∀ s, 0 ≤ s → s ≤ T →
      (∫ z in B ×ˢ Ioc 0 s, (f (H z))^2 ∂ν) ≤
        s^2 * (∫ z in B ×ˢ Ioc 0 s, (directionGrad G e (H z))^2 ∂ν)) ∧
    (∀ {s : ℕ → ℝ}, (∀ n, 0 < s n) → (∀ n, s n ≤ T) → Antitone s →
      Tendsto s atTop (𝓝 0) →
      Tendsto (fun n ↦ (∫ z in B ×ˢ Ioc 0 (s n), (f (H z))^2 ∂ν) / (s n)^2) atTop (𝓝 0)) := by
  let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  obtain ⟨a, af, ag⟩ := bounded_lipschitz_global_weak_extension oΩ bΩ ch mf mg weak
  obtain ⟨b,R,_⟩ := ambient_graph_chart_trace a hA line hg hB
  have pull {Q : E → Prop} (p : ∀ᵐ y ∂(ℒ).restrict Ω, Q y) :
      ∀ᵐ x ∂μ.restrict B, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), Q (H (x,t)) := by
    have W : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 T), Q (H z) := by
      apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
      filter_upwards [hH.quasiMeasurePreserving.ae ((ae_restrict_iff' oΩ.measurableSet).1 p)]
        with z hz hz'
      exact hz (inside z.1 hz'.1 z.2 hz'.2)
    rw [← Measure.prod_restrict] at W
    exact ae_ae_of_ae_prod W
  have j : Ioc (0:ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1.le
  have i : Icc (0:ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1
  have tr : ChartStripTrace T (f ∘ H) b := by
    filter_upwards [R,pull af] with x h eq
    let P (s : ℝ) := b x + (∫ t in 0..s, inner ℝ (a.val.2 (H (x,t))) e)
    refine ⟨P,h.1.mono i,h.2.1,?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono_set _ j) h.2.2,eq] with t ht ht'
    exact ht'.symm.trans ht
  have zb : ∀ᵐ x ∂μ.restrict B, b x = 0 := by
    filter_upwards [tr,zero] with x ⟨P,cP,eP,eqP⟩ ⟨v,eqv,vl⟩
    exact eP.symm.trans (vertical_inward_limit_eq_trace hT cP (eqv.trans eqP) vl).symm
  let L : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) e
  have LE (y : E) : L y = inner ℝ y e :=
    InnerProductSpace.toDual_apply.trans (real_inner_comm _ _)
  have mG : MemLp (directionGrad G e ∘ H) 2 ν := by
    have m := (L.comp_memLp' mg).comp_measurePreserving hH
    simpa only [Function.comp_def, LE, directionGrad] using m
  have bounds (s : ℝ) (s₀ : 0 ≤ s) (st : s ≤ T) :
      (∫ z in B ×ˢ Ioc 0 s, (f (H z))^2 ∂ν) ≤
        s^2 * (∫ z in B ×ˢ Ioc 0 s, (directionGrad G e (H z))^2 ∂ν) := by
    apply vertical_strip_product_zero_bound_acl s₀ (mf.comp_measurePreserving hH) mG
    have ss : Ioc (0:ℝ) s ⊆ Ioc 0 T := fun _ h ↦ ⟨h.1,h.2.trans st⟩
    filter_upwards [R,pull af,pull ag,zb] with x h eqf eqg bx
    filter_upwards [ae_mono (Measure.restrict_mono_set _ (ss.trans j)) h.2.2,
      ae_mono (Measure.restrict_mono_set _ ss) eqf, ae_restrict_mem (μ:=volume)
        (measurableSet_Ioc : MeasurableSet (Ioc 0 s))] with t hP hf ht
    change f (H (x,t)) = ∫ u in 0..t, directionGrad G e (H (x,u))
    rw [← hf,hP,bx,zero_add]
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    apply integral_congr_ae
    have htT : Ioc (0:ℝ) t ⊆ Ioc 0 T := fun _ h ↦ ss ⟨h.1,h.2.trans ht.2⟩
    have eqg' : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 t),
        a.val.2 (H (x,u)) = G (H (x,u)) :=
      ae_mono (Measure.restrict_mono_set _ htT) eqg
    exact eqg'.mono (fun _ h ↦ congrArg (fun v : E ↦ inner ℝ v e) h)
  exact ⟨bounds,fun p le a l ↦ vertical_strip_normalized_energy_vanishes hB p a l mG
    (fun n ↦ bounds _ (p n).le (le n))⟩

#print axioms weak_zero_approach_strip_energy
#print axioms weak_zero_representative_strip_energy
end
end WassersteinHarmonicMapUniqueness
