import MathProofs.PersuasionSignalProtocol

/-! Realization of the matching compact-family upper bound using only the
observed states, with each decision implemented by two possible signals. -/
namespace JointPriorBiasPersuasion
open MeasureTheory ProbabilityTheory Set
noncomputable section

local instance historyMeasurable (n : ℕ) : MeasurableSpace (History n) := ⊤
local instance historyMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (History n) :=
  ⟨fun _ => trivial⟩

def stateHistoryProtocol (f : ChoiceRule) : AdaptiveProtocol History where
  initial := Measure.dirac PUnit.unit
  initialProb := inferInstance
  step := fun n i => Kernel.deterministic
    (fun ω : History n => (⟨i,ω⟩ : History (n+1))) measurable_from_top
  stepMarkov := fun _ _ => inferInstance
  use := f
  meas₁ := fun _ => measurable_from_top
  meas₂ := fun _ => measurable_from_top
  meas₃ := fun _ => measurable_from_top

theorem state_history_conditional_dirac (f : ChoiceRule) (n : ℕ) (ω : History n) :
    (stateHistoryProtocol f).conditional n ω = Measure.dirac ω := by
  induction n with
  | zero =>
    cases ω
    rfl
  | succ n ih =>
    rw [AdaptiveProtocol.conditional, ih]
    let k : History n → History (n+1) := fun x => ⟨ω.1,x⟩
    have hk : Measurable k := measurable_from_top
    change (Kernel.deterministic k hk) ∘ₘ Measure.dirac ω.2 = Measure.dirac ω
    rw [Measure.deterministic_comp_eq_map hk, Measure.map_dirac hk]
    rfl

theorem state_history_average_as_given (f : ChoiceRule) (n : ℕ) (ω : History n) :
    (stateHistoryProtocol f).averagedRule n ω = f n ω := by
  have h1 : ((stateHistoryProtocol f).averagedRule n ω).x₁ = (f n ω).x₁ := by
    change (∫ a, (f n a).x₁ ∂((stateHistoryProtocol f).conditional n ω)) = _
    rw [state_history_conditional_dirac, integral_dirac]
  have h2 : ((stateHistoryProtocol f).averagedRule n ω).x₂ = (f n ω).x₂ := by
    change (∫ a, (f n a).x₂ ∂((stateHistoryProtocol f).conditional n ω)) = _
    rw [state_history_conditional_dirac, integral_dirac]
  have h3 : ((stateHistoryProtocol f).averagedRule n ω).x₃ = (f n ω).x₃ := by
    change (∫ a, (f n a).x₃ ∂((stateHistoryProtocol f).conditional n ω)) = _
    rw [state_history_conditional_dirac, integral_dirac]
  generalize (stateHistoryProtocol f).averagedRule n ω = a at h1 h2 h3 ⊢
  generalize f n ω = b at h1 h2 h3 ⊢
  cases a
  cases b
  simp_all

theorem state_history_regret_as_given (f : ChoiceRule) {b : ℝ} (hb : Admissible b) (T : ℕ) :
    (stateHistoryProtocol f).regret b T = totalRegret b T f := by
  rw [AdaptiveProtocol.adaptive_regret_eq_state_history _ _ hb T]
  congr 1
  funext n ω
  exact state_history_average_as_given f n ω

theorem state_history_action_implementation (f : ChoiceRule) (n : ℕ) (ω : History n) :
    aggregate (twoSignal (f n ω)) = (stateHistoryProtocol f).use n ω :=
  binary_implementation (f n ω)

theorem compact_family_empirical_policy_regret {b : ℝ} (hb : Admissible b) (T : ℕ) :
    (stateHistoryProtocol empiricalRule).regret b T ≤ (1:ℝ)/4 + Real.sqrt T/2 := by
  rw [state_history_regret_as_given _ hb]
  exact compact_family_upper_bound hb T

#print axioms state_history_conditional_dirac
#print axioms state_history_action_implementation
#print axioms compact_family_empirical_policy_regret
end
end JointPriorBiasPersuasion
