import MathProofs.DecisionStoppingTimingMeasureBenchmark
import MathProofs.DecisionStoppingTimingMeasureProjectComposition
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set
noncomputable section
universe u
variable {A:ℕ→Type u} [∀ k,MeasurableSpace (A k)]

def lastSignal (A:ℕ→Type u):∀ k,History A k→A k
  | 0,x=>x
  | _+1,x=>x.2

theorem lastSignal_measurable (k:ℕ):Measurable (lastSignal A k):=by
  cases k with
  | zero=>exact measurable_id
  | succ k=>exact measurable_snd

theorem lastSignal_map (j:∀ k,Measure (History A k)) (a:∀ k,Measure (A k))
    (I:j 0=a 0) (J:∀ k,Joint (j k) (a (k+1)) (j (k+1))) (k:ℕ):
    (j k).map (lastSignal A k)=a k:=by
  cases k with
  | zero=>change (j 0).map id=a 0;rw [Measure.map_id,I]
  | succ k=>exact (J k).2

theorem actual_stage_marginal (j:∀ k,Measure (History A k)) (a:∀ k,Measure (A k))
    (I:j 0=a 0) (J:∀ k,Joint (j k) (a (k+1)) (j (k+1))) (n k:ℕ) (H:k≤n):
    (j n).map (lastSignal A k ∘ project A n k H)=a k:=by
  rw [←Measure.map_map (lastSignal_measurable k) (project_measurable n k H),project_preserves j a J n k H,
    lastSignal_map j a I J]

#print axioms actual_stage_marginal
end
end DecisionStoppingTiming.MeasureCoupling
