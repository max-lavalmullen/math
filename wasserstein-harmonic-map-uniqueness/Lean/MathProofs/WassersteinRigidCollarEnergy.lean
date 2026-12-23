import MathProofs.WassersteinRigidCollarGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Convert the geometric collar cover to a genuine Lebesgue energy bound,
and pass a finite collection of normalized strip estimates to the collar. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped Topology NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (Measure.prod (volume : Measure X) (volume : Measure ℝ))

def rigidInwardPlaqueMap {Ω : Set E} (p : InwardBoundaryPlaque Ω) : (X × ℝ) ≃ᵐ E :=
  let S : (X × ℝ) ≃ᵐ (X × ℝ) :=
    { toFun := fun z ↦ (z.1,z.2+p.g z.1)
      invFun := fun z ↦ (z.1,z.2-p.g z.1)
      left_inv := fun z ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun z ↦ Prod.ext rfl (sub_add_cancel _ _)
      measurable_toFun := measurable_fst.prodMk (measurable_snd.add (p.mg.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (p.mg.comp measurable_fst)) }
  S.trans p.A

theorem rigidInwardPlaqueMap_preserving {Ω : Set E} (p : InwardBoundaryPlaque Ω) :
    MeasurePreserving (rigidInwardPlaqueMap p) ν ℒ :=
  p.preserving.comp (graphShear_measurePreserving (volume : Measure X) p.mg)

theorem inwardPlaqueStrip_energy_eq {Ω : Set E} (p : InwardBoundaryPlaque Ω) (s : ℝ)
    (F : E → ℝ) :
    (∫ x in inwardPlaqueStrip p s,F x) =
      ∫ z in p.B ×ˢ Ioc 0 s, F (p.A (z.1,z.2+p.g z.1)) ∂ν :=
  (rigidInwardPlaqueMap_preserving p).setIntegral_image_emb
    (rigidInwardPlaqueMap p).measurableEmbedding F _

theorem finite_inward_strip_energy_cover {Ω D : Set E} (mD : MeasurableSet D)
    {ι : Type*} (S : Finset ι) (p : ι → InwardBoundaryPlaque Ω) (s : ι → ℝ)
    (cov : D ⊆ ⋃ j ∈ (S : Set ι), inwardPlaqueStrip (p j) (s j))
    {F : E → ℝ} (iF : Integrable F ℒ) (nn : ∀ x, 0 ≤ F x) :
    (∫ x in D,F x) ≤
      ∑ j ∈ S, ∫ z in (p j).B ×ˢ Ioc 0 (s j), F ((p j).A (z.1,z.2+(p j).g z.1)) ∂ν := by
  classical
  let J (j : ι) := inwardPlaqueStrip (p j) (s j)
  have hJ (j : ι) : MeasurableSet (J j) :=
    (rigidInwardPlaqueMap (p j)).measurableEmbedding.measurableSet_image'
      ((p j).mB.prod measurableSet_Ioc)
  have bd : ∀ x, D.indicator F x ≤ ∑ j ∈ S, (J j).indicator F x := by
    intro x
    have JP (j : ι) : 0 ≤ (J j).indicator F x := by
      by_cases h : x ∈ J j <;> simp [h,nn x]
    by_cases hx : x ∈ D
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (cov hx)
      obtain ⟨js,hxj⟩ := mem_iUnion.mp hj
      rw [indicator_of_mem hx,← indicator_of_mem hxj F]
      exact Finset.single_le_sum (fun k _ ↦ JP k) js
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun j _ ↦ JP j
  have W := integral_mono (iF.indicator mD)
    (integrable_finset_sum _ fun j _ ↦ iF.indicator (hJ j)) bd
  rw [integral_indicator mD,integral_finset_sum _ (fun j _ ↦ iF.indicator (hJ j))] at W
  refine W.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [integral_indicator (hJ j)]
  exact inwardPlaqueStrip_energy_eq (p j) (s j) F

theorem normalized_collar_energy_of_finite_strips {Ω : Set E} (oΩ : IsOpen Ω)
    {ι : Type*} (S : Finset ι) (p : ι → InwardBoundaryPlaque Ω) (ε C : ι → ℝ)
    (ep : ∀ j ∈ S, 0 < ε j) (Cp : ∀ j ∈ S, 0 < C j)
    (cov : ∀ r > 0, (∀ j ∈ S, r ≤ ε j) →
      Ω ∩ {x | infDist x Ωᶜ < r} ⊆ ⋃ j ∈ (S : Set ι), inwardPlaqueStrip (p j) (C j*r))
    {F : E → ℝ} (iF : Integrable F ℒ) (nn : ∀ x, 0 ≤ F x)
    {δ : ℕ → ℝ} (dp : ∀ n, 0 < δ n) (dL : Tendsto δ atTop (𝓝 0))
    (localE : ∀ j ∈ S, Tendsto (fun n ↦
      (∫ z in (p j).B ×ˢ Ioc 0 (C j*(5*δ n)), F ((p j).A (z.1,z.2+(p j).g z.1)) ∂ν) /
        (C j*(5*δ n))^2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x in Ω ∩ {x | infDist x Ωᶜ ≤ 4*δ n},F x) / (δ n)^2)
      atTop (𝓝 0) := by
  classical
  let r (n : ℕ) := 5*δ n
  let D (n : ℕ) := Ω ∩ {x | infDist x Ωᶜ ≤ 4*δ n}
  let I (j : ι) (n : ℕ) :=
    ∫ z in (p j).B ×ˢ Ioc 0 (C j*r n), F ((p j).A (z.1,z.2+(p j).g z.1)) ∂ν
  have L (j : ι) (hj : j ∈ S) : Tendsto (fun n ↦ I j n/(δ n)^2) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (C j*5)^2 * (I j n/(C j*r n)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (localE j hj).const_mul ((C j*5)^2)
    apply h.congr
    intro n
    change (C j*5)^2 * (I j n/(C j*(5*δ n))^2) = I j n/(δ n)^2
    field_simp [ne_of_gt (dp n),ne_of_gt (Cp j hj)] <;> ring
  have Z : Tendsto (fun n ↦ ∑ j ∈ S, I j n/(δ n)^2) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum S fun j hj ↦ L j hj
  have rL : Tendsto r atTop (𝓝 0) := by simpa only [r,mul_zero] using dL.const_mul 5
  have hr : ∀ᶠ n in atTop, ∀ j ∈ S, r n ≤ ε j :=
    (eventually_all_finset S).mpr fun j hj ↦
      (rL.eventually_lt_const (ep j hj)).mono fun _ h ↦ h.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Z
  · exact Eventually.of_forall fun _ ↦ div_nonneg (integral_nonneg nn) (sq_nonneg _)
  · filter_upwards [hr] with n nr
    have mD : MeasurableSet (D n) := oΩ.measurableSet.inter
      (isClosed_le (continuous_infDist_pt Ωᶜ) continuous_const).measurableSet
    have dd : D n ⊆ Ω ∩ {x | infDist x Ωᶜ < r n} := by
      intro x hx
      exact ⟨hx.1,hx.2.trans_lt (show 4*δ n < r n by dsimp [r]; linarith [dp n])⟩
    have W := finite_inward_strip_energy_cover mD S p (fun j ↦ C j*r n)
      (dd.trans (cov _ (mul_pos (by norm_num) (dp n)) nr)) iF nn
    change (∫ x in D n,F x)/(δ n)^2 ≤ ∑ j ∈ S, I j n/(δ n)^2
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right W (sq_nonneg _)

#print axioms rigidInwardPlaqueMap_preserving
#print axioms inwardPlaqueStrip_energy_eq
#print axioms finite_inward_strip_energy_cover
#print axioms normalized_collar_energy_of_finite_strips
end
end WassersteinHarmonicMapUniqueness
