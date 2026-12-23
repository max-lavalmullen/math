import MathProofs.WassersteinConfinedOptimalCoupling
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise metric dual inequality for a smooth target test. It avoids
a measurable selection of optimal couplings over source pairs. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
section Taylor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem taylor_bound_of_gradient_lip {K : Set H} (cK : Convex ℝ K)
    {f : H → ℝ} {G : H → H} (der : ∀ u ∈ K, HasFDerivAt f (innerSL ℝ (G u)) u)
    {L : ℝ} (L0 : 0 ≤ L) (lip : ∀ u ∈ K, ∀ v ∈ K, ‖G u-G v‖ ≤ L*‖u-v‖)
    {u v : H} (hu : u ∈ K) (hv : v ∈ K) :
    f v-f u-⟪G u,v-u⟫_ℝ ≤ L*‖v-u‖^2 := by
  let ζ (t : ℝ) := u+t • (v-u)
  let g (t : ℝ) := f (ζ t)-t*⟪G u,v-u⟫_ℝ
  have incl (t : ℝ) (ht : t ∈ Icc 0 1) : ζ t ∈ K := by
    have F := cK hu hv (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
    change (1-t) • u+t • v ∈ K at F
    have eq : ζ t = (1-t) • u+t • v := by
      simp only [ζ,smul_sub,sub_smul,one_smul]; abel
    rwa [eq]
  have dg (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt g (⟪G (ζ t)-G u,v-u⟫_ℝ) t := by
    have dz : HasDerivAt ζ (v-u) t := by
      simpa [ζ] using ((hasDerivAt_id t).smul_const (v-u)).const_add u
    have a := (der _ (incl t ht)).comp_hasDerivAt t dz
    have b := (hasDerivAt_id t).mul_const ⟪G u,v-u⟫_ℝ
    convert a.sub b using 1
    simp only [innerSL_apply, inner_sub_left, id, one_mul]
  have B (t : ℝ) (ht : t ∈ Icc 0 1) : ‖⟪G (ζ t)-G u,v-u⟫_ℝ‖ ≤ L*‖v-u‖^2 := by
    rw [Real.norm_eq_abs]
    have l := lip (ζ t) (incl t ht) u hu
    have eq : ζ t-u = t • (v-u) := by dsimp [ζ]; abel
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at l
    calc
      _ ≤ ‖G (ζ t)-G u‖*‖v-u‖ := abs_real_inner_le_norm _ _
      _ ≤ (L*(t*‖v-u‖))*‖v-u‖ := mul_le_mul_of_nonneg_right l (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg L0 (sq_nonneg ‖v-u‖),
        mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg L0 (sq_nonneg ‖v-u‖))]
  have b := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x hx ↦ (dg x hx).hasDerivWithinAt) (fun x hx ↦ B x ⟨hx.1,hx.2.le⟩)
  have b' := (le_abs_self (g 1-g 0)).trans (by simpa only [Real.norm_eq_abs, mul_one] using b)
  have hb : f v-⟪G u,v-u⟫_ℝ-f u ≤ L*‖v-u‖^2 := by
    simpa only [g,ζ,zero_smul,one_smul,add_zero, add_sub_cancel,zero_mul,one_mul,sub_zero] using b'
  linarith

theorem transport_dual_young (u v A : H) {t : ℝ} (ht : 0 < t) :
    ⟪A,v-u⟫_ℝ/t ≤ ‖v-u‖^2/(2*t^2)+‖A‖^2/2 := by
  have h := real_inner_le_norm A (v-u)
  have q := sq_nonneg (‖v-u‖/t-‖A‖)
  have s : ‖v-u‖^2/(2*t^2) = (‖v-u‖/t)^2/2 := by rw [div_pow,div_div,mul_comm]
  rw [s]
  have k := div_le_div_of_nonneg_right h ht.le
  rw [mul_div_assoc] at k
  nlinarith

end Taylor
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)

abbrev dualEuclidean (n : ℕ) : Coord n ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.measurableEquiv (Fin n)).symm
local notation "eH" => dualEuclidean q

private theorem dual_cost (z : Y×Y) :
    ENNReal.ofReal (‖eH z.1-eH z.2‖^2) = quadraticCost z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [quadraticCost,Real.norm_eq_abs,sq_abs]
  rfl

theorem confined_transport_test_increment (hK : IsCompact K)
    (a b : ProbabilityMeasure K) {φ : H → ℝ} {G : H → H}
    (hφ : Continuous φ) (hG : Continuous G)
    {L t : ℝ} (ht : 0 < t)
    (tay : ∀ u ∈ eH '' K, ∀ v ∈ eH '' K,
      φ v-φ u-⟪G u,v-u⟫_ℝ ≤ L*‖v-u‖^2) :
    ((∫ y, φ (eH y) ∂confinedLaw b) -
      ∫ x, φ (eH x) ∂confinedLaw a)/t -
        (∫ x, ‖G (eH x)‖^2 ∂confinedLaw a)/2 ≤
    (1+2*t*L)*(confinedProbabilityDist a b^2/(2*t^2)) := by
  obtain ⟨π,hπ,pa,pb,pc⟩ := confined_optimal_quadratic_coupling hK a b
  letI := hπ
  let e := eH
  have eC := (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous
  let F (x : Y) := φ (e x)
  let N (x : Y) := ‖G (e x)‖^2
  let Q (z : Y × Y) := ‖e z.1-e z.2‖^2
  have fC : Continuous F := hφ.comp eC
  have nC : Continuous N := (hG.comp eC).norm.pow 2
  have qC : Continuous Q := ((eC.comp continuous_fst).sub (eC.comp continuous_snd)).norm.pow 2
  have aeK (u : ProbabilityMeasure K) : ∀ᵐ z ∂confinedLaw u, z ∈ K := by
    unfold confinedLaw
    exact ((MeasurableEmbedding.subtype_coe hK.measurableSet).ae_map_iff).2
      (ae_of_all _ (fun z : K ↦ z.property))
  have ak : ∀ᵐ z ∂π, z.1 ∈ K := ae_of_ae_map (p:=fun x ↦ x ∈ K) measurable_fst.aemeasurable (pa.symm ▸ aeK a)
  have bk : ∀ᵐ z ∂π, z.2 ∈ K := ae_of_ae_map (p:=fun x ↦ x ∈ K) measurable_snd.aemeasurable (pb.symm ▸ aeK b)
  have iC (f : Y×Y → ℝ) (hf : Continuous f) : Integrable f π := by
    obtain ⟨C,hC⟩ := (hK.prod hK).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable C (by
      filter_upwards [ak,bk] with z az bz
      exact hC z ⟨az,bz⟩)
  have Iq : Integrable Q π := iC Q qC
  have fa : Integrable (F ∘ Prod.fst) π := iC _ (fC.comp continuous_fst)
  have fb : Integrable (F ∘ Prod.snd) π := iC _ (fC.comp continuous_snd)
  have na : Integrable (N ∘ Prod.fst) π := iC _ (nC.comp continuous_fst)
  have qm : (∫ z, Q z ∂π) = confinedProbabilityDist a b^2 := by
    have h : ENNReal.ofReal (∫ z, Q z ∂π) = ENNReal.ofReal (confinedProbabilityDist a b^2) := by
      rw [ofReal_integral_eq_lintegral_ofReal Iq (ae_of_all _ fun z ↦ sq_nonneg _),
        ← confined_wassersteinSquared_eq_ofReal hK,← pc]
      apply lintegral_congr
      exact dual_cost
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z ↦ sq_nonneg _) (sq_nonneg _)).mp h
  let c := (1+2*t*L)/(2*t^2)
  have le : ∀ᵐ z ∂π, (F z.2-F z.1)/t-N z.1/2 ≤ c*Q z := by
    filter_upwards [ak,bk] with z az bz
    have s := tay (e z.1) (mem_image_of_mem _ az) (e z.2) (mem_image_of_mem _ bz)
    have D := div_le_div_of_nonneg_right s ht.le
    have y := transport_dual_young (e z.1) (e z.2) (G (e z.1)) ht
    rw [norm_sub_rev] at y D
    rw [sub_div,sub_div,mul_div_assoc] at D
    change (F z.2-F z.1)/t-N z.1/2 ≤ _
    have C : c*Q z = Q z/(2*t^2)+L*(Q z/t) := by dsimp [c]; field_simp; ring
    rw [C]
    unfold F N Q
    rw [sub_div]
    linarith
  have Z := integral_mono_ae (((fb.sub fa).div_const t).sub (na.div_const 2))
    (Iq.const_mul c) le
  change (∫ z, (F z.2-F z.1)/t-N z.1/2 ∂π) ≤ ∫ z, c*Q z ∂π at Z
  have I : (∫ z, (F z.2-F z.1)/t-N z.1/2 ∂π) =
      (∫ z, (F z.2-F z.1)/t ∂π)-(∫ z, N z.1/2 ∂π) :=
    integral_sub ((fb.sub fa).div_const t) (na.div_const 2)
  have S : (∫ z, F z.2-F z.1 ∂π) = (∫ z, F z.2 ∂π)-(∫ z, F z.1 ∂π) := integral_sub fb fa
  rw [I,integral_div,integral_div,S,integral_const_mul,qm] at Z
  have e1 := integral_map measurable_fst.aemeasurable fC.measurable.aestronglyMeasurable (μ:=π)
  have e2 := integral_map measurable_snd.aemeasurable fC.measurable.aestronglyMeasurable (μ:=π)
  have en := integral_map measurable_fst.aemeasurable nC.measurable.aestronglyMeasurable (μ:=π)
  rw [pa] at e1 en
  rw [pb] at e2
  rw [← e1,← e2,← en] at Z
  convert Z using 1
  dsimp [c]
  ring

#print axioms taylor_bound_of_gradient_lip
#print axioms transport_dual_young
#print axioms confined_transport_test_increment
end
end WassersteinHarmonicMapUniqueness
