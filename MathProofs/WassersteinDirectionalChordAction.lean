import MathProofs.WassersteinDirectionalObservableFlux
import MathProofs.WassersteinDirectionalAverage

/-! The original Euclidean projected kinetic action is jointly Borel in
source and direction, and exact under rescaling of the direction. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000
variable {d q : ℕ}
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q
local notation "T" => phaseCoordinatesToEuclidean d

def chordAction (κ : Kernel X Y) (v : Fin d → P → Y) (x z : E) : ℝ :=
  ∫ y, ‖dualEuclidean q (phaseDirectionalVelocity z v ((T).symm x,y))‖^2 ∂κ ((T).symm x)

theorem chordAction_nonneg (κ : Kernel X Y) (v : Fin d → P → Y) (x z : E) :
    0 ≤ chordAction κ v x z :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem phase_directional_velocity_smul (v : Fin d → P → Y) (c : ℝ) (z : E) (p : P) :
    phaseDirectionalVelocity (c • z) v p = c • phaseDirectionalVelocity z v p := by
  unfold phaseDirectionalVelocity
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (c*z i) • v i p = c • (z i • v i p)
  rw [smul_smul]

theorem chordAction_smul (κ : Kernel X Y) (v : Fin d → P → Y) (x z : E) (c : ℝ) :
    chordAction κ v x (c • z) = c^2*chordAction κ v x z := by
  unfold chordAction
  have sm (w : Y) : dualEuclidean q (c • w) = c • dualEuclidean q w :=
    (phaseCoordinatesToEuclidean q).map_smul c w
  simp only [phase_directional_velocity_smul,sm,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,integral_const_mul]

theorem chordAction_measurable (κ : Kernel X Y) [IsMarkovKernel κ] {v : Fin d → P → Y}
    (mv : ∀ i, Measurable (v i)) : Measurable (fun p : E×E ↦ chordAction κ v p.1 p.2) := by
  let φ : (E×E) → X := fun x ↦ (T).symm x.1
  have mφ : Measurable φ := (T).symm.continuous.measurable.comp measurable_fst
  let f : (E×E)×Y → ℝ := fun p ↦
    ‖dualEuclidean q (phaseDirectionalVelocity p.1.2 v (φ p.1,p.2))‖^2
  have mf : Measurable f := by
    unfold f phaseDirectionalVelocity
    apply Measurable.pow_const _ _
    apply Measurable.norm
    apply (dualEuclidean q).measurable.comp
    exact Finset.measurable_fun_sum _ (fun i _ ↦
      ((continuous_source_coord i).measurable.comp (measurable_snd.comp measurable_fst)).smul
        ((mv i).comp ((mφ.comp measurable_fst).prodMk measurable_snd)))
  exact (mf.stronglyMeasurable.integral_kernel_prod_right'
    (κ:=κ.comap φ mφ)).measurable

def chordAverage (Ω : Set E) (κ : Kernel X Y) (v : Fin d → P → Y)
    (t : ℝ) (x z : E) : ℝ :=
  ∫ u, Ω.indicator (fun w ↦ chordAction κ v w z) (x+(u*t) • z) ∂directionTime

theorem chordAverage_nonneg (Ω : Set E) (κ : Kernel X Y) (v : Fin d → P → Y)
    (t : ℝ) (x z : E) : 0 ≤ chordAverage Ω κ v t x z :=
  integral_nonneg fun u ↦ indicator_nonneg (fun w _ ↦ chordAction_nonneg κ v w z) _

theorem chordAverage_measurable {Ω : Set E} (mΩ : MeasurableSet Ω)
    (κ : Kernel X Y) [IsMarkovKernel κ] {v : Fin d → P → Y} (mv : ∀ i, Measurable (v i))
    (t : ℝ) : Measurable (fun p : E×E ↦ chordAverage Ω κ v t p.1 p.2) := by
  have m : Measurable (fun p : E×E ↦ (Ω ×ˢ (univ : Set E)).indicator
      (fun p ↦ chordAction κ v p.1 p.2) p) :=
    (chordAction_measurable κ mv).indicator (mΩ.prod MeasurableSet.univ)
  have mp : Measurable (fun p : (E×E)×ℝ ↦
      (p.1.1+(p.2*t) • p.1.2,p.1.2)) :=
    ((measurable_fst.comp measurable_fst).add
      ((measurable_snd.mul_const t).smul (measurable_snd.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst)
  have eq (p : (E×E)×ℝ) :
      (Ω ×ˢ (univ : Set E)).indicator (fun w ↦ chordAction κ v w.1 w.2)
        (p.1.1+(p.2*t) • p.1.2,p.1.2) =
      Ω.indicator (fun w ↦ chordAction κ v w p.1.2) (p.1.1+(p.2*t) • p.1.2) := by
    by_cases hp : p.1.1+(p.2*t) • p.1.2 ∈ Ω <;> simp [hp]
  have mm : Measurable (fun p : (E×E)×ℝ ↦
      Ω.indicator (fun w ↦ chordAction κ v w p.1.2) (p.1.1+(p.2*t) • p.1.2)) :=
    (funext eq) ▸ m.comp mp
  exact (mm.stronglyMeasurable.integral_prod_right' (ν:=directionTime)).measurable

#print axioms phase_directional_velocity_smul
#print axioms chordAction_smul
#print axioms chordAction_measurable
#print axioms chordAverage_measurable
end
end WassersteinHarmonicMapUniqueness
