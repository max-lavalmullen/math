import MathProofs.WassersteinPhaseEuclideanWeak
import MathProofs.WassersteinTwoSidedGraphTrace

/-! The zero-extended observable difference has zero inward trace on
every graph chart with a genuinely exterior reflected strip. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))
local notation "T" => (phaseCoordinatesToEuclidean d)

theorem global_weak_exterior_zero_inward {Ω : Set E} (bΩ : Bornology.IsBounded Ω)
    {f : E → ℝ} {G : E → E}
    (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ) (h : globalWeakGradient f G)
    (out : ∀ x ∉ Ω, f x = 0)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s)
    (outside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,g x-t) ∉ Ω) :
    ∀ᵐ x ∂μ.restrict B, ∃ v : ℝ → ℝ, ContinuousOn v (Ici 0) ∧ v 0 = 0 ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), f (A (x,t+g x)) = v t := by
  have fc : HasCompactSupport f := by
    apply bΩ.isCompact_closure.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (out x (fun hm ↦ hn (subset_closure hm)))
  let a : zeroDirichletGraph (Set.univ : Set E) :=
    ⟨(mf.toLp f,mG.toLp G),ambient_graph_mem_of_compact_global_weak mf mG fc h⟩
  have eq : a.val.1 =ᵐ[ℒ] f := mf.coeFn_toLp
  let H (z : Z × ℝ) := A (z.1,z.2+g z.1)
  let R (z : Z × ℝ) := (z.1,-z.2)
  have hp : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  have rp : MeasurePreserving R ν ν :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  have ep := (hp.comp rp).quasiMeasurePreserving.ae eq
  have hz : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 s), a.val.1 (A (z.1,g z.1-z.2)) = 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self ep,
      ae_restrict_mem (μ:=ν) (hB.prod measurableSet_Ioc)] with z ee zz
    have Q : (H ∘ R) z = A (z.1,g z.1-z.2) := by
      change A (z.1,-z.2+g z.1) = _
      rw [show -z.2+g z.1 = g z.1-z.2 by ring]
    change a.val.1 ((H ∘ R) z) = f ((H ∘ R) z) at ee
    rw [Q] at ee
    exact ee.trans (out _ (outside z.1 zz.1 z.2 zz.2))
  have result := ambient_graph_zero_trace_of_reflected_zero a hA line hg hB hs hz
  have ef : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 s), a.val.1 (H z) = f (H z) :=
    ae_mono Measure.restrict_le_self (hp.quasiMeasurePreserving.ae eq)
  rw [← Measure.prod_restrict] at ef
  filter_upwards [result,ae_ae_of_ae_prod ef] with x ⟨v,vc,v0,ve⟩ ex
  refine ⟨v,vc,v0,?_⟩
  have sub : Ioc 0 s ⊆ Ici (0:ℝ) := fun _ ht ↦ ht.1.le
  filter_upwards [ae_mono (Measure.restrict_mono_set _ sub) ve,ex] with t hv ht
  exact ht.symm.trans hv

theorem phase_observable_difference_zero_inward {U : Set X}
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (mU : MeasurableSet U) (bU : Bornology.IsBounded U)
    (h : PhaseSameBoundaryFunctional U κ η v w)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s)
    (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, (T).symm (A (x,t+g x)) ∈ U)
    (outside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, (T).symm (A (x,g x-t)) ∉ U)
    {f : Y → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∀ᵐ x ∂μ.restrict B, ∃ a : ℝ → ℝ, ContinuousOn a (Ici 0) ∧ a 0 = 0 ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        (∫ y, f y ∂κ ((T).symm (A (x,t+g x)))) -
        (∫ y, f y ∂η ((T).symm (A (x,t+g x)))) = a t := by
  let Ω := (T).symm ⁻¹' U
  have bΩ : Bornology.IsBounded Ω := by
    have Q : Ω = T '' U := by
      ext x
      constructor
      · intro hx
        exact ⟨(T).symm x,hx,(T).apply_symm_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change (T).symm (T y) ∈ U
        simpa only [(T).symm_apply_apply] using hy
    rw [Q]
    exact (T).toContinuousLinearMap.lipschitz.isBounded_image bU
  obtain ⟨ma,mg,grad⟩ := phase_observable_difference_euclidean_global_weakL2 hv hw mU
    (bU.measure_lt_top (μ:=volume)) h hf hfc
  have z := global_weak_exterior_zero_inward bΩ ma mg grad (fun x hx ↦
    indicator_of_notMem hx _) hA line hg hB hs outside
  filter_upwards [z,ae_restrict_mem (μ:=μ) hB] with x ⟨a,ac,a0,ae⟩ hx
  refine ⟨a,ac,a0,?_⟩
  filter_upwards [ae,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t ht ti
  simpa only [Function.comp_apply,indicator_of_mem (inside x hx t ti)] using ht

#print axioms global_weak_exterior_zero_inward
#print axioms phase_observable_difference_zero_inward
end
end WassersteinHarmonicMapUniqueness
