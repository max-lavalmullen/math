import MathProofs.WassersteinBoundedSmoothGraphApprox
import MathProofs.WassersteinLocalSobolevTrace

/-! Uniformly bounded smooth Sobolev approximants converge in L² on an
actual boundary chart to the intrinsic trace of the original field. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))
local notation "A₀" => (zeroDirichletGraph (Set.univ : Set E))

theorem ChartStripTrace.ae_norm_le {B : Set X} {T M : ℝ} (hT : 0 < T)
    {F : X × ℝ → ℝ} {b : Lp ℝ 2 (μ.restrict B)} (tr : ChartStripTrace T F b)
    (bounded : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 T), ‖F z‖ ≤ M) :
    ∀ᵐ x ∂μ.restrict B, ‖b x‖ ≤ M := by
  rw [← Measure.prod_restrict] at bounded
  filter_upwards [tr,ae_ae_of_ae_prod bounded] with x ⟨P,hP,p0,eq⟩ hb
  rw [← p0]
  refine vertical_continuous_trace_order hT hP.norm continuousOn_const ?_
  filter_upwards [eq,hb] with t he h
  rwa [← he]

theorem ambient_smooth_sequence_chart_trace_local {Ω : Set E} (oΩ : IsOpen Ω)
    (w : A₀) {u : E → ℝ} {M M' : ℝ}
    (ew : (⇑w.val.1) =ᵐ[(ℒ).restrict Ω] u)
    (bounded : ∀ᵐ x ∂(ℒ).restrict Ω, ‖u x‖ ≤ M)
    {f : ℕ → E → ℝ} (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (bf : ∀ n x, ‖f n x‖ ≤ M')
    (L : Tendsto (fun n ↦ smoothGraphPair (hs n) (hc n)) atTop (𝓝 w.val))
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0) + t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B)
    {T : ℝ} (hT : 0 < T) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 T, A (x,t+g x) ∈ Ω) :
    ∃ (b : Lp ℝ 2 (μ.restrict B)) (m : ∀ n, MemLp (fun x ↦ f n (A (x,g x))) 2 (μ.restrict B)),
      (∀ n, ∀ᵐ x ∂μ.restrict B, ‖(m n).toLp _ x‖ ≤ M') ∧
      Tendsto (fun n ↦ (m n).toLp (fun x ↦ f n (A (x,g x)))) atTop (𝓝 b) ∧
      ChartStripTrace T (fun z ↦ u (A (z.1,z.2+g z.1))) b ∧
      (∀ᵐ x ∂μ.restrict B, ‖b x‖ ≤ M) := by
  obtain ⟨b,m,lim,tr⟩ := ambient_graph_chart_trace_of_smooth_sequence w hs hc L hA line hg hB
  refine ⟨b,m,?_,lim,?_⟩
  · intro n
    exact (m n).coeFn_toLp.mono fun x hx ↦ by rw [hx]; exact bf n _
  · let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
    have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
    have pair : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 T), w.val.1 (H z) = u (H z) := by
      apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
      have p := hH.quasiMeasurePreserving.ae ((ae_restrict_iff' oΩ.measurableSet).1 ew)
      filter_upwards [p] with z hz h
      exact hz (inside z.1 h.1 z.2 h.2)
    rw [← Measure.prod_restrict] at pair
    have fibers := ae_ae_of_ae_prod pair
    have strip : ChartStripTrace T (fun z ↦ u (H z)) b := by
      filter_upwards [tr,fibers] with x h ef
      let P (s : ℝ) := b x + (∫ t in 0..s, inner ℝ (w.val.2 (H (x,t))) e)
      have i : Icc (0:ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1
      have j : Ioc (0:ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1.le
      refine ⟨P,h.1.mono i,h.2.1,?_⟩
      filter_upwards [ae_mono (Measure.restrict_mono_set _ j) h.2.2,ef] with t ht eq
      exact eq.symm.trans ht
    refine ⟨strip,strip.ae_norm_le hT ?_⟩
    apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
    have p := hH.quasiMeasurePreserving.ae ((ae_restrict_iff' oΩ.measurableSet).1 bounded)
    filter_upwards [p] with z hz h
    exact hz (inside z.1 h.1 z.2 h.2)

theorem bounded_smooth_approximants_chart_trace {Ω : Set E} (oΩ : IsOpen Ω)
    (u : A₀) {M : ℝ} (hM : 0 ≤ M)
    (bounded : ∀ᵐ x ∂(ℒ).restrict Ω, ‖u.val.1 x‖ ≤ M)
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0) + t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B)
    {T : ℝ} (hT : 0 < T) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 T, A (x,t+g x) ∈ Ω) :
    ∃ (w : A₀) (f : ℕ → E → ℝ)
      (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
      (b : Lp ℝ 2 (μ.restrict B)) (m : ∀ n, MemLp (fun x ↦ f n (A (x,g x))) 2 (μ.restrict B)),
      (⇑w.val.1) =ᵐ[(ℒ).restrict Ω] (⇑u.val.1) ∧
      (⇑w.val.2) =ᵐ[(ℒ).restrict Ω] (⇑u.val.2) ∧
      (∀ n x, ‖f n x‖ ≤ M+1) ∧
      Tendsto (fun n ↦ smoothGraphPair (hs n) (hc n)) atTop (𝓝 w.val) ∧
      (∀ n, ∀ᵐ x ∂μ.restrict B, ‖(m n).toLp _ x‖ ≤ M+1) ∧
      Tendsto (fun n ↦ (m n).toLp (fun x ↦ f n (A (x,g x)))) atTop (𝓝 b) ∧
      ChartStripTrace T (fun z ↦ u.val.1 (A (z.1,z.2+g z.1))) b ∧
      (∀ᵐ x ∂μ.restrict B, ‖b x‖ ≤ M) := by
  obtain ⟨w,f,hs,hc,ew,eg,bf,L⟩ := bounded_smooth_ambient_graph_approximation u hM bounded
  obtain ⟨b,m,bmn,l,tr,br⟩ := ambient_smooth_sequence_chart_trace_local
    oΩ w ew bounded hs hc bf L hA line hg hB hT inside
  exact ⟨w,f,hs,hc,b,m,ew,eg,bf,L,bmn,l,tr,br⟩

theorem local_lipschitz_bounded_smooth_approximation {k : ℕ}
    {Ω : Set (SourceEuclidean (k+1))}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : SourceEuclidean (k+1) → ℝ} {G : SourceEuclidean (k+1) → SourceEuclidean (k+1)}
    (mf : MemLp f 2 volume) (mg : MemLp G 2 volume)
    (weak : ∀ z, weakDirectionalDerivative volume Ω z f (directionGrad G z))
    {M : ℝ} (hM : 0 ≤ M) (bounded : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ M) :
    ∃ (w : zeroDirichletGraph (univ : Set (SourceEuclidean (k+1))))
      (a : ℕ → SourceEuclidean (k+1) → ℝ)
      (hs : ∀ n, ContDiff ℝ ∞ (a n)) (hc : ∀ n, HasCompactSupport (a n)),
      (⇑w.val.1) =ᵐ[volume.restrict Ω] f ∧
      (⇑w.val.2) =ᵐ[volume.restrict Ω] G ∧
      (∀ n x, ‖a n x‖ ≤ M+1) ∧
      Tendsto (fun n ↦ smoothGraphPair (hs n) (hc n)) atTop (𝓝 w.val) := by
  obtain ⟨u,ef,eg⟩ := bounded_lipschitz_global_weak_extension oΩ bΩ ch mf mg weak
  have bu : ∀ᵐ x ∂volume.restrict Ω, ‖u.val.1 x‖ ≤ M := by
    filter_upwards [ef,bounded] with x h b
    rwa [h]
  obtain ⟨w,a,hs,hc,wf,wg,ba,L⟩ := bounded_smooth_ambient_graph_approximation u hM bu
  exact ⟨w,a,hs,hc,wf.trans ef,wg.trans eg,ba,L⟩

#print axioms ChartStripTrace.ae_norm_le
#print axioms ambient_smooth_sequence_chart_trace_local
#print axioms bounded_smooth_approximants_chart_trace
#print axioms local_lipschitz_bounded_smooth_approximation
end
end WassersteinHarmonicMapUniqueness
