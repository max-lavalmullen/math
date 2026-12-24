import MathProofs.OrderValueLimit
import MathProofs.OrderValueFourAtomModel

namespace OrderValue
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def atomicMeasure {n : ℕ} (X : Law n) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (X.p i) • Measure.dirac (X.x i)

instance atomicProbability {n : ℕ} (X : Law n) : IsProbabilityMeasure (atomicMeasure X) where
  measure_univ := by
    unfold atomicMeasure
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem,
      Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => X.pp i), X.mass, ENNReal.ofReal_one]

private theorem oneAtomic_integrable (p : ℝ≥0∞) (a : ℝ) (f : ℝ → ℝ) (hp : p ≠ ⊤) :
    Integrable f (p • Measure.dirac a) :=
  (integrable_dirac (a := a) (f := f) (enorm_lt_top)).smul_measure
    hp

theorem integrable_atomic {n : ℕ} (X : Law n) (f : ℝ → ℝ) :
    Integrable f (atomicMeasure X) := by
  unfold atomicMeasure
  apply integrable_finset_sum_measure.mpr
  intro i _
  exact oneAtomic_integrable _ _ f ENNReal.ofReal_ne_top

theorem atomic_stage {n : ℕ} (X : Law n) :
    integralStage (atomicMeasure X) id = stop X := by
  funext t
  unfold integralStage atomicMeasure stop
  rw [integral_finset_sum_measure]
  · simp only [id_eq, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (X.pp _), smul_eq_mul]
  · intro i _
    exact oneAtomic_integrable _ _ (fun x => max (id x) t) ENNReal.ofReal_ne_top

def nonnegId (x : ℝ) := max x 0

theorem atomic_nonnegId_stage {n : ℕ} (X : Law n) :
    integralStage (atomicMeasure X) nonnegId = stop X := by
  funext t
  unfold integralStage atomicMeasure stop
  rw [integral_finset_sum_measure]
  · simp only [nonnegId, integral_smul_measure, integral_dirac, max_eq_left (X.xp _),
      ENNReal.toReal_ofReal (X.pp _), smul_eq_mul]
  · intro i _
    exact oneAtomic_integrable _ _ (fun x => max (nonnegId x) t) ENNReal.ofReal_ne_top

theorem ratio_finite_iff_integrable (q : ℝ) (hq : 0 ≤ q) :
    (∀ {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k),
      q * value (revealedThreeTree X Y Z) ≤ value (hiddenThreeTree X Y Z)) ↔
    (∀ (P Q S : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
      (X Y Z : ℝ → ℝ), Measurable X → Measurable Y → Measurable Z →
      Integrable X P → Integrable Y Q → Integrable Z S →
      (∀ x, 0 ≤ X x) → (∀ x, 0 ≤ Y x) → (∀ x, 0 ≤ Z x) →
      q * rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ≤
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z)) := by
  constructor
  · intro h P Q S iP iQ iS X Y Z hx hy hz ix iy iz px py pz
    exact integral_inequality_of_finite P Q S X Y Z hx hy hz ix iy iz px py pz hq h
  · intro h n m k X Y Z
    have hm : Measurable nonnegId := measurable_id.max measurable_const
    have hp (x : ℝ) : 0 ≤ nonnegId x := le_max_right _ _
    simpa only [atomic_nonnegId_stage, hF_stop, rF_stop] using
      h (atomicMeasure X) (atomicMeasure Y) (atomicMeasure Z) nonnegId nonnegId nonnegId hm hm hm
        (integrable_atomic X _) (integrable_atomic Y _) (integrable_atomic Z _) hp hp hp

theorem ratio_integrable_iff_four_atoms (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ (P Q S : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
      (X Y Z : ℝ → ℝ), Measurable X → Measurable Y → Measurable Z →
      Integrable X P → Integrable Y Q → Integrable Z S →
      (∀ x, 0 ≤ X x) → (∀ x, 0 ≤ Y x) → (∀ x, 0 ≤ Z x) →
      q * rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ≤
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z)) ↔
    (∀ X Y Z : Law 4,
      q * value (revealedThreeTree X Y Z) ≤ value (hiddenThreeTree X Y Z)) :=
  (ratio_finite_iff_integrable q hq0).symm.trans (four_atom_policy_iff q hq0 hq1)

#print axioms ratio_integrable_iff_four_atoms
#print axioms atomicProbability
#print axioms atomic_stage
#print axioms atomic_nonnegId_stage
#print axioms ratio_finite_iff_integrable
end
end OrderValue
