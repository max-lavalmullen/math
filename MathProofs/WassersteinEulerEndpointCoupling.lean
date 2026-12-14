import MathProofs.WassersteinDynamicCouplingBound
import MathProofs.WassersteinEulerWeightedAction

/-! The law of the two endpoints of a finite Euler path is an admissible
coupling with a sharp mesh-length times action bound. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "e" => MeasurableEquiv.symm (EuclideanSpace.measurableEquiv (Fin q))

theorem confined_euler_coupling_upper {Z ι : Type*} [MeasurableSpace Z]
    (m : Measure Z) [IsProbabilityMeasure m] (hK : IsCompact K)
    (a b : ProbabilityMeasure K) {F G : Z → Y} (mF : Measurable F) (mG : Measurable G)
    (Flaw : m.map F = confinedLaw a) (Glaw : m.map G = confinedLaw b)
    (S : Finset ι) (h : ι → ℝ) (hn : ∀ i ∈ S, 0 ≤ h i)
    (v : ι → Z → H) (iv : ∀ i ∈ S, Integrable (fun x ↦ ‖v i x‖^2) m)
    (disp : ∀ᵐ x ∂m, e (G x)-e (F x) = ∑ i ∈ S, h i • v i x) :
    confinedProbabilityDist a b^2 ≤ (∑ i ∈ S, h i) * ∑ i ∈ S, h i*(∫ x, ‖v i x‖^2 ∂m) := by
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
  let C := ∑ i ∈ S, h i
  let A (x : Z) := ∑ i ∈ S, h i*‖v i x‖^2
  have nC : 0 ≤ C := Finset.sum_nonneg hn
  have iA : Integrable A m :=
    integrable_finset_sum _ fun i hi ↦ (iv i hi).const_mul (h i)
  have nA (x : Z) : 0 ≤ A x := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hn i hi) (sq_nonneg _)
  have L : (∫⁻ z, quadraticCost z ∂π) ≤ ENNReal.ofReal (C*∫ x, A x ∂m) := by
    rw [show π = m.map fm from rfl,lintegral_map (quadraticCost_measurable q) mfm]
    simp_rw [cost]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (C*A x) ∂m := by
        apply lintegral_mono_ae
        filter_upwards [disp] with x dx
        change ENNReal.ofReal (‖e (G x)-e (F x)‖^2) ≤ _
        rw [dx]
        exact ENNReal.ofReal_le_ofReal (finite_euler_displacement_sq_le_action S h hn (fun i ↦ v i x))
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (iA.const_mul C)
          (ae_of_all _ fun x ↦ mul_nonneg nC (nA x)),integral_const_mul]
  have main := bπ.trans L
  rw [confined_wassersteinSquared_eq_ofReal hK] at main
  have H0 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg nC (integral_nonneg nA))).mp main
  have iEq : (∫ x, A x ∂m) = ∑ i ∈ S, h i*(∫ x, ‖v i x‖^2 ∂m) := by
    unfold A
    rw [integral_finset_sum _ (fun i hi ↦ (iv i hi).const_mul (h i))]
    apply Finset.sum_congr rfl
    exact fun i _ ↦ integral_const_mul _ _
  exact H0.trans_eq (congrArg (fun z : ℝ ↦ C*z) iEq)

#print axioms confined_euler_coupling_upper
end
end WassersteinHarmonicMapUniqueness
