import MathProofs.OrderValueHorizonExactReduction
import MathProofs.OrderValueExactTransfer

namespace OrderValue
open MeasureTheory Filter
noncomputable section

/-- Attainable ratios on the entire bounded finite-support class. -/
def horizonFiniteRatios (n : ℕ) : Set ℝ :=
  {r | ∃ (m : Fin n→ℕ) (Y : (i : Fin n)→Law (m i)),
      (∀ i,m i ≤ sharpPanelSize (horizonPanelBound n)) ∧
      0<revealedOrder (fun i => stop (Y i)) ∧
      hiddenOrder (fun i => stop (Y i))/revealedOrder (fun i => stop (Y i))=r}

/-- Attainable ratios on arbitrary independent integrable marginals,
represented by probability measures on the real line. -/
def horizonIntegrableRatios (n : ℕ) : Set ℝ :=
  {r | ∃ (P : Fin n→Measure ℝ) (X : Fin n→ℝ→ℝ),
      (∀ i, IsProbabilityMeasure (P i)) ∧
      (∀ i,Measurable (X i)) ∧ (∀ i,Integrable (X i) (P i)) ∧
      (∀ i,∀ᵐ x ∂P i,0≤X i x) ∧
      0<revealedOrder (fun i => integralStage (P i) (X i)) ∧
      hiddenOrder (fun i => integralStage (P i) (X i))/
        revealedOrder (fun i => integralStage (P i) (X i))=r}

/-- Exact equality of attainable ratio sets, not merely equality of
infima or an approximation for bounded payoffs. -/
theorem horizon_ratios_eq_finite (n : ℕ) :
    horizonIntegrableRatios n=horizonFiniteRatios n := by
  ext r
  constructor
  · rintro ⟨P,X,prob,hx,ix,px,hR,E⟩
    letI : ∀ i, IsProbabilityMeasure (P i) := prob
    obtain ⟨m,Y,hm,M,H,R⟩ := integral_horizon_exact_reduction
      (fun _ : Fin n => ℝ) P X hx ix px
    refine ⟨m,Y,hm,?_,?_⟩
    · rwa [R]
    · rwa [H,R]
  · rintro ⟨m,Y,hm,hR,E⟩
    let P (i : Fin n) := atomicMeasure (Y i)
    let X (_ : Fin n) := nonnegId
    have stages : (fun i => integralStage (P i) (X i))=(fun i => stop (Y i)) := by
      funext i
      exact atomic_nonnegId_stage (Y i)
    refine ⟨P,X,(fun i => atomicProbability (Y i)),?_,?_,?_,?_,?_⟩
    · intro i
      exact measurable_id.max measurable_const
    · intro i
      exact integrable_atomic (Y i) _
    · intro i
      exact Eventually.of_forall (fun x => le_max_right x 0)
    · rwa [stages]
    · rwa [stages]

#print axioms horizon_ratios_eq_finite
end
end OrderValue
