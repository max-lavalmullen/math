import MathProofs.WassersteinConfinedMetric
import MathProofs.WassersteinDirectionalAverage
import MathProofs.WassersteinFiniteMassAction

/-! A path law integrating its velocities yields a coupling of its
endpoint marginals, with the sharp squared displacement/action bound. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "e" => MeasurableEquiv.symm (EuclideanSpace.measurableEquiv (Fin q))

theorem confined_dynamic_coupling_upper {Z : Type*} [MeasurableSpace Z]
    (m : Measure Z) [IsProbabilityMeasure m] (hK : IsCompact K)
    (a b : ProbabilityMeasure K) {F G : Z → Y} (mF : Measurable F) (mG : Measurable G)
    (Flaw : m.map F = confinedLaw a) (Glaw : m.map G = confinedLaw b)
    (v : Z × ℝ → H) (mv : AEStronglyMeasurable v (m.prod directionTime))
    (iv : Integrable (fun p ↦ ‖v p‖^2) (m.prod directionTime))
    (disp : ∀ᵐ x ∂m, e (G x) - e (F x) = ∫ u, v (x,u) ∂directionTime) :
    confinedProbabilityDist a b^2 ≤ ∫ p, ‖v p‖^2 ∂m.prod directionTime := by
  let fm (x : Z) := (F x,G x)
  let π := m.map fm
  have mfm : Measurable fm := mF.prodMk mG
  have hF : π.map Prod.fst = confinedLaw a := by
    rw [show π = m.map fm from rfl,Measure.map_map measurable_fst mfm]
    exact Flaw
  have hG : π.map Prod.snd = confinedLaw b := by
    rw [show π = m.map fm from rfl,Measure.map_map measurable_snd mfm]
    exact Glaw
  have bπ : wassersteinSquared (confinedLaw a) (confinedLaw b) ≤
      ∫⁻ z, quadraticCost z ∂π := by
    unfold wassersteinSquared
    let π' : {p : Measure (Y×Y) // p.map Prod.fst = confinedLaw a ∧ p.map Prod.snd = confinedLaw b} :=
      ⟨π,hF,hG⟩
    exact iInf_le (fun j : {p : Measure (Y×Y) // p.map Prod.fst = confinedLaw a ∧
      p.map Prod.snd = confinedLaw b} ↦ ∫⁻ z, quadraticCost z ∂j.val) π' 
  have cost (x : Z) : quadraticCost (fm x) = ENNReal.ofReal (‖e (G x) - e (F x)‖^2) := by
    unfold quadraticCost fm
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (F x j - G x j)^2 = ‖G x j - F x j‖^2
    rw [Real.norm_eq_abs,sq_abs]
    ring
  have iA : Integrable (fun x ↦ ∫ u, ‖v (x,u)‖^2 ∂directionTime) m :=
    iv.integral_prod_left
  have aev : ∀ᵐ x ∂m, 0 ≤ ∫ u, ‖v (x,u)‖^2 ∂directionTime :=
    ae_of_all _ (fun x ↦ integral_nonneg (fun u ↦ sq_nonneg _))
  have L : (∫⁻ z, quadraticCost z ∂π) ≤ ENNReal.ofReal (∫ p, ‖v p‖^2 ∂m.prod directionTime) := by
    rw [show π = m.map fm from rfl,lintegral_map (quadraticCost_measurable q) mfm]
    simp_rw [cost]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (∫ u, ‖v (x,u)‖^2 ∂directionTime) ∂m := by
        apply lintegral_mono_ae
        have mV := mv.prodMk_left
        filter_upwards [disp,iv.prod_right_ae,mV] with x hx ix mx
        rw [hx]
        exact ENNReal.ofReal_le_ofReal (norm_integral_sq_le_action
          ((memLp_two_iff_integrable_sq_norm mx).mpr ix))
      _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal iA aev, ← integral_prod _ iv]
  have main := bπ.trans L
  rw [confined_wassersteinSquared_eq_ofReal hK] at main
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ ↦ sq_nonneg _))).mp main

#print axioms confined_dynamic_coupling_upper
end
end WassersteinHarmonicMapUniqueness
