import MathProofs.JointPriorBiasPersuasion

/-! Exact observable response events of the compact persuasion family.
The three Radon–Nikodym densities sum to one almost everywhere, so the
response reduction also handles genuinely nonatomic signals. -/
namespace JointPriorBiasPersuasion
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {S : Type*} [MeasurableSpace S]

private theorem SignalLaws.le_reference (K : SignalLaws S) :
    K.P₁ ≤ K.reference ∧ K.P₂ ≤ K.reference ∧ K.P₃ ≤ K.reference := by
  constructor
  · exact (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  constructor
  · exact (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  · exact Measure.le_add_left le_rfl

theorem SignalLaws.density_sum_ae (K : SignalLaws S) :
    ∀ᵐ s ∂K.reference, K.l₁ s + K.l₂ s + K.l₃ s = 1 := by
  letI := K.prob₁
  letI := K.prob₂
  letI := K.prob₃
  letI : IsFiniteMeasure K.reference := by unfold SignalLaws.reference; infer_instance
  filter_upwards [Measure.rnDeriv_self K.reference,
    Measure.rnDeriv_add (K.P₁+K.P₂) K.P₃ K.reference,
    Measure.rnDeriv_add K.P₁ K.P₂ K.reference, Measure.rnDeriv_lt_top K.P₁ K.reference,
    Measure.rnDeriv_lt_top K.P₂ K.reference, Measure.rnDeriv_lt_top K.P₃ K.reference]
    with s hs ha hb h₁ h₂ h₃
  have he : K.P₁.rnDeriv K.reference s + K.P₂.rnDeriv K.reference s +
      K.P₃.rnDeriv K.reference s = 1 := by
    change (K.P₁+K.P₂+K.P₃).rnDeriv K.reference s = 1 at hs
    simp only [Pi.add_apply] at ha hb
    rw [ha,hb] at hs
    exact hs
  have ht := congrArg ENNReal.toReal he
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁.ne,h₂.ne⟩) h₃.ne,
    ENNReal.toReal_add h₁.ne h₂.ne,ENNReal.toReal_one] at ht

theorem SignalLaws.receiver_accept_event_ae (K : SignalLaws S) {b : ℝ} (hb : Admissible b) :
    ∀ᵐ s ∂K.reference, s ∈ K.accept ↔ 0 ≤ score b (K.l₁ s) (K.l₂ s) (K.l₃ s) := by
  filter_upwards [K.density_sum_ae] with s hsum
  exact K.density_accept hb (hsum ▸ zero_lt_one)

theorem SignalLaws.receiver_accept_event_each_state (K : SignalLaws S) {b : ℝ} (hb : Admissible b) :
    (∀ᵐ s ∂K.P₁, s ∈ K.accept ↔ 0 ≤ score b (K.l₁ s) (K.l₂ s) (K.l₃ s)) ∧
    (∀ᵐ s ∂K.P₂, s ∈ K.accept ↔ 0 ≤ score b (K.l₁ s) (K.l₂ s) (K.l₃ s)) ∧
    (∀ᵐ s ∂K.P₃, s ∈ K.accept ↔ 0 ≤ score b (K.l₁ s) (K.l₂ s) (K.l₃ s)) := by
  obtain ⟨h₁,h₂,h₃⟩ := K.le_reference
  have h := K.receiver_accept_event_ae hb
  exact ⟨h₁.absolutelyContinuous.ae_le h,h₂.absolutelyContinuous.ae_le h,h₃.absolutelyContinuous.ae_le h⟩

theorem aggregateLaws_eq_accept_probs (K : SignalLaws S) :
    (aggregateLaws K).x₁ = K.P₁.real K.accept ∧
    (aggregateLaws K).x₂ = K.P₂.real K.accept ∧
    (aggregateLaws K).x₃ = K.P₃.real K.accept := by
  letI := K.prob₁
  letI := K.prob₂
  letI := K.prob₃
  letI : IsFiniteMeasure K.reference := by unfold SignalLaws.reference; infer_instance
  obtain ⟨h₁,h₂,h₃⟩ := K.le_reference
  exact ⟨Measure.setIntegral_toReal_rnDeriv h₁.absolutelyContinuous K.accept,
    Measure.setIntegral_toReal_rnDeriv h₂.absolutelyContinuous K.accept,
    Measure.setIntegral_toReal_rnDeriv h₃.absolutelyContinuous K.accept⟩

#print axioms SignalLaws.density_sum_ae
#print axioms SignalLaws.receiver_accept_event_each_state
#print axioms aggregateLaws_eq_accept_probs
end
end JointPriorBiasPersuasion
