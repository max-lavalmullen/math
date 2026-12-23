import MathProofs.WassersteinJacobianDensity
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The Minty parameter x+y gives a Lipschitz chart of a monotone graph.
If both marginal laws are AC, the chart projections have invertible
differentials almost surely under the reparameterized law. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal InnerProductSpace MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsAddHaarMeasure m]

def mintySum (p : E × E) : E := p.1 + p.2

def MonotoneCouplingSet (G : Set (E × E)) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, 0 ≤ ⟪p.1-q.1,p.2-q.2⟫_ℝ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem minty_coordinate_le {G : Set (E × E)} (h : MonotoneCouplingSet G)
    {p q : E × E} (hp : p ∈ G) (hq : q ∈ G) :
    dist p.1 q.1 ≤ dist (mintySum p) (mintySum q) ∧
    dist p.2 q.2 ≤ dist (mintySum p) (mintySum q) := by
  have he := norm_add_sq_real (p.1-q.1) (p.2-q.2)
  rw [show p.1-q.1+(p.2-q.2) = mintySum p-mintySum q by
    unfold mintySum; abel] at he
  simp only [dist_eq_norm]
  have hm := h p hp q hq
  constructor
  · by_contra! L
    have Z := mul_self_lt_mul_self (norm_nonneg (mintySum p-mintySum q)) L
    nlinarith [sq_nonneg ‖p.2-q.2‖]
  · by_contra! L
    have Z := mul_self_lt_mul_self (norm_nonneg (mintySum p-mintySum q)) L
    nlinarith [sq_nonneg ‖p.1-q.1‖]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem minty_sum_injective {G : Set (E × E)} (h : MonotoneCouplingSet G) :
    InjOn mintySum G := by
  intro p hp q hq eq
  obtain ⟨A,B⟩ := minty_coordinate_le h hp hq
  rw [eq,dist_self] at A B
  exact Prod.ext (dist_le_zero.mp A) (dist_le_zero.mp B)

omit [FiniteDimensional ℝ E] in
theorem minty_chart {G : Set (E × E)} (h : MonotoneCouplingSet G) (hG : IsCompact G) :
    ∃ X Y : E → E, (∀ p ∈ G, X (mintySum p) = p.1 ∧ Y (mintySum p) = p.2) ∧
      LipschitzOnWith 1 X (mintySum '' G) ∧ LipschitzOnWith 1 Y (mintySum '' G) ∧
      Measurable X ∧ Measurable Y := by
  classical
  let X₀ (z : E) := ((Function.invFunOn mintySum G z).1)
  let Y₀ (z : E) := ((Function.invFunOn mintySum G z).2)
  let S := mintySum '' G
  have A : ∀ p ∈ G, X₀ (mintySum p) = p.1 ∧ Y₀ (mintySum p) = p.2 := by
    intro p hp
    have eq := (minty_sum_injective h).leftInvOn_invFunOn hp
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  have B : LipschitzOnWith 1 X₀ S ∧ LipschitzOnWith 1 Y₀ S := by
    constructor <;> apply LipschitzOnWith.of_dist_le_mul <;>
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    · simpa only [(A p hp).1,(A q hq).1,NNReal.coe_one,one_mul]
        using (minty_coordinate_le h hp hq).1
    · simpa only [(A p hp).2,(A q hq).2,NNReal.coe_one,one_mul]
        using (minty_coordinate_le h hp hq).2
  have mS : MeasurableSet S := (hG.image
    (show Continuous (mintySum : E × E → E) from continuous_fst.add continuous_snd)).measurableSet
  let X := S.piecewise X₀ (fun _ ↦ (0:E))
  let Y := S.piecewise Y₀ (fun _ ↦ (0:E))
  have ex : EqOn X X₀ S := piecewise_eqOn _ _ _
  have ey : EqOn Y Y₀ S := piecewise_eqOn _ _ _
  refine ⟨X,Y,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [ex (mem_image_of_mem _ hp),ey (mem_image_of_mem _ hp)]
    exact A p hp
  · intro x hx y hy
    rw [ex hx,ex hy]
    exact B.1 hx hy
  · intro x hx y hy
    rw [ey hx,ey hy]
    exact B.2 hx hy
  · exact B.1.continuousOn.measurable_piecewise continuous_const.continuousOn mS
  · exact B.2.continuousOn.measurable_piecewise continuous_const.continuousOn mS

theorem haar_null_image_of_lipschitzOn {F : E → E} {s : Set E} {c : ℝ≥0}
    (h : LipschitzOnWith c F s) (hz : m s = 0) :
    m (F '' s) = 0 := by
  let H : Measure E := μH[Module.finrank ℝ E]
  have hv : H ≪ m := absolutelyContinuous_isAddHaarMeasure H m
  have vh : m ≪ H := absolutelyContinuous_isAddHaarMeasure m H
  apply vh
  apply le_antisymm _ (zero_le _)
  have B := h.hausdorffMeasure_image_le (d:=(Module.finrank ℝ E : ℝ)) (by positivity)
  change H (F '' s) ≤ (c : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * H s at B
  simpa only [hv hz,mul_zero] using B

theorem chart_ac_of_ac_projection {ρ : Measure E} {F : E → E} {s : Set E} {c : ℝ≥0}
    (hF : Measurable F) (hL : LipschitzOnWith c F s)
    (hρ : ∀ᵐ z ∂ρ, z ∈ s) (h : ρ.map F ≪ m) : ρ ≪ m := by
  refine AbsolutelyContinuous.mk ?_
  intro t mt ht
  have hz : m (t ∩ s) = 0 := measure_mono_null inter_subset_left ht
  have hL' : LipschitzOnWith c F (t ∩ s) := hL.mono inter_subset_right
  have zi := haar_null_image_of_lipschitzOn (m:=m) hL' hz
  obtain ⟨N,hN,mN,zN⟩ := exists_measurable_superset_of_null zi
  have n : ρ (F ⁻¹' N) = 0 := (Measure.map_apply hF mN).symm.trans (h zN)
  have incl : t ∩ s ⊆ F ⁻¹' N := fun z hz ↦ hN (mem_image_of_mem F hz)
  have zz : ρ (t ∩ s) = 0 := measure_mono_null incl n
  rw [← Measure.restrict_apply mt, restrict_eq_self_of_ae_mem hρ] at zz
  exact zz

theorem chart_ae_invertible_projection {ρ : Measure E} {F : E → E} {s : Set E} {c : ℝ≥0}
    (hF : Measurable F) (hL : LipschitzOnWith c F s)
    (hρ : ∀ᵐ z ∂ρ, z ∈ s) (h : ρ.map F ≪ m) :
    ∃ t ⊆ s, MeasurableSet t ∧ (∀ᵐ z ∂ρ, z ∈ t) ∧
      ∀ z ∈ t, HasFDerivWithinAt F (fderivWithin ℝ F s z) t z ∧
        (fderivWithin ℝ F s z).det ≠ 0 := by
  have ac : ρ ≪ m := chart_ac_of_ac_projection hF hL hρ h
  have diff : ∀ᵐ z ∂ρ, z ∈ s ∧ DifferentiableWithinAt ℝ F s z := by
    filter_upwards [hρ,ac.ae_le (hL.ae_differentiableWithinAt_of_mem (μ:=m))] with z hz hd
    exact ⟨hz,hd hz⟩
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.mp diff)
  let r := Nᶜ
  have ar : ∀ᵐ z ∂ρ, z ∈ r := by simpa only [ae_iff,r,mem_compl_iff,not_not, setOf_mem_eq] using zN
  have good {z} (hz : z ∈ r) : z ∈ s ∧ DifferentiableWithinAt ℝ F s z := by
    by_contra H
    exact hz (hN H)
  have Hd (z) (hz : z ∈ r) : HasFDerivWithinAt F (fderivWithin ℝ F s z) r z :=
    (good hz).2.hasFDerivWithinAt.mono (fun _ hy ↦ (good hy).1)
  have det := jacobian_chart_det_ne_zero_of_push_ac hF Hd ar h
  have both : ∀ᵐ z ∂ρ, z ∈ r ∧ (fderivWithin ℝ F s z).det ≠ 0 := ar.and det
  obtain ⟨M,hM,mM,zM⟩ := exists_measurable_superset_of_null (ae_iff.mp both)
  let t := Mᶜ
  have all {z} (hz : z ∈ t) : z ∈ r ∧ (fderivWithin ℝ F s z).det ≠ 0 := by
    by_contra H
    exact hz (hM H)
  refine ⟨t,fun _ hz ↦ (good (all hz).1).1,mM.compl,?_,?_⟩
  · simpa only [ae_iff,t,mem_compl_iff,not_not,setOf_mem_eq] using zM
  · intro z hz
    exact ⟨(Hd z (all hz).1).mono (fun _ hy ↦ (all hy).1),(all hz).2⟩

#print axioms minty_sum_injective
#print axioms minty_chart
#print axioms haar_null_image_of_lipschitzOn
#print axioms chart_ac_of_ac_projection
#print axioms chart_ae_invertible_projection
end
end WassersteinHarmonicMapUniqueness
