import MathProofs.SequentialDyadicLookup

/-! The cached bilinear phase identity is independent of the two panel counts and the observation span. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 800000

noncomputable def phaseScaleSpan (n m : ℕ) (T c : ℝ) : ℝ := T*c/((n:ℝ)*m)

theorem exp_grid_phaseSpan {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (T c : ℝ)
    (p : QNode n) (q : QNode m) :
    Real.exp (c*compositeNode 0 1 n p*compositeNode 0 T m q) =
      let v := phaseScaleSpan n m T c
      let α := (nodeOffsetQ p.2 : ℝ)
      let β := (nodeOffsetQ q.2 : ℝ)
      Real.exp (v*(p.1:ℕ))^(q.1:ℕ) * Real.exp (v*β)^(p.1:ℕ) *
        Real.exp (v*α)^(q.1:ℕ) * Real.exp (v*α*β) := by
  have hp := quadNode_real_as_offset 1 n p
  have hq : compositeNode 0 T m q = T/(m:ℝ)*((q.1:ℕ)+(nodeOffsetQ q.2 : ℝ)) := by
    unfold compositeNode panelCenter panelPoint panelStep
    rcases q with ⟨j,k,t⟩
    cases t <;> simp [nodeOffsetQ,positivePanelNode] <;> ring
  norm_num at hp hq
  rw [hp,hq]
  have h := exp_bilinear_phase (phaseScaleSpan n m T c) (nodeOffsetQ p.2) (nodeOffsetQ q.2) p.1 q.1
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  convert h using 2
  unfold phaseScaleSpan
  field_simp [hn',hm'] <;> ring

structure GridExpLookupSpan (n m : ℕ) where
  coarse : Fin n → Fin m → DyadicBox
  timeToOffset : Fin n → PanelOffset → DyadicBox
  observationToOffset : Fin m → PanelOffset → DyadicBox
  offsets : PanelOffset → PanelOffset → DyadicBox

def GridExpLookupSpan.Valid {n m : ℕ} (E : GridExpLookupSpan n m) (T c : ℝ) : Prop :=
  let v := phaseScaleSpan n m T c
  (∀ j k, (E.coarse j k).Holds ((Real.exp (v*(j:ℕ)))^(k:ℕ))) ∧
    (∀ j β, (E.timeToOffset j β).Holds ((Real.exp (v*nodeOffsetQ β))^(j:ℕ))) ∧
    (∀ k α, (E.observationToOffset k α).Holds ((Real.exp (v*nodeOffsetQ α))^(k:ℕ))) ∧
    (∀ α β, (E.offsets α β).Holds (Real.exp (v*nodeOffsetQ α*nodeOffsetQ β)))

def GridExpLookupSpan.eval {n m : ℕ} (E : GridExpLookupSpan n m) (p : QNode n) (q : QNode m) : DyadicBox :=
  (((E.coarse p.1 q.1).mul (E.timeToOffset p.1 q.2)).mul (E.observationToOffset q.1 p.2)).mul
    (E.offsets p.2 q.2)

theorem GridExpLookupSpan.eval_sound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {E : GridExpLookupSpan n m} {T c : ℝ} (h : E.Valid T c) (p : QNode n) (q : QNode m) :
    (E.eval p q).Holds (Real.exp (c*compositeNode 0 1 n p*compositeNode 0 T m q)) := by
  rw [exp_grid_phaseSpan hn hm T]
  exact holds_mul (holds_mul (holds_mul (h.1 p.1 q.1) (h.2.1 p.1 q.2)) (h.2.2.1 q.1 p.2)) (h.2.2.2 p.2 q.2)

def gridScaleSpan (n m : ℕ) (T C : DyadicBox) : DyadicBox := ((ratio 1 (n*m : ℕ)).mul T).mul C

theorem gridScaleSpan_sound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {S C : DyadicBox} {T c : ℝ} (hT : S.Holds T) (hc : C.Holds c) : (gridScaleSpan n m S C).Holds (phaseScaleSpan n m T c) := by
  have h := (holds_ratio 1 (n*m : ℕ) (by exact_mod_cast Nat.mul_pos hn hm))
  convert holds_mul (holds_mul h hT) hc using 1
  unfold phaseScaleSpan
  push_cast
  ring

def gridCoarseSpan {n m : ℕ} (S C : DyadicBox) (j : Fin n) (k : Fin m) : Option DyadicBox :=
  powExpChecked ((gridScaleSpan n m S C).mul (castNatBox j)) k

def gridTimeToOffsetSpan {n : ℕ} (m : ℕ) (S C : DyadicBox) (j : Fin n) (β : PanelOffset) : Option DyadicBox :=
  powExpChecked ((gridScaleSpan n m S C).mul (ratBox (nodeOffsetQ β))) j

def gridObsToOffsetSpan {m : ℕ} (n : ℕ) (S C : DyadicBox) (k : Fin m) (α : PanelOffset) : Option DyadicBox :=
  powExpChecked ((gridScaleSpan n m S C).mul (ratBox (nodeOffsetQ α))) k

def gridOffsetPairSpan (n m : ℕ) (S C : DyadicBox) (α β : PanelOffset) : Option DyadicBox :=
  expChecked (((gridScaleSpan n m S C).mul (ratBox (nodeOffsetQ α))).mul (ratBox (nodeOffsetQ β)))

theorem GridExpLookupSpan.valid_of_replay {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : n ≤ 128) (hM : m ≤ 128) {E : GridExpLookupSpan n m} {S C : DyadicBox} {T c : ℝ}
    (hT : S.Holds T) (hc : C.Holds c)
    (h₁ : ∀ j k, gridCoarseSpan S C j k = some (E.coarse j k))
    (h₂ : ∀ j β, gridTimeToOffsetSpan m S C j β = some (E.timeToOffset j β))
    (h₃ : ∀ k α, gridObsToOffsetSpan n S C k α = some (E.observationToOffset k α))
    (h₄ : ∀ α β, gridOffsetPairSpan n m S C α β = some (E.offsets α β)) : E.Valid T c := by
  have hv := gridScaleSpan_sound hn hm hT hc
  exact ⟨fun j k ↦ powExpChecked_sound (holds_mul hv (holds_castNatBox j)) (k.isLt.trans_le hM) (h₁ j k),
    fun j β ↦ powExpChecked_sound (holds_mul hv (holds_ratBox (nodeOffsetQ β))) (j.isLt.trans_le hN) (h₂ j β),
    fun k α ↦ powExpChecked_sound (holds_mul hv (holds_ratBox (nodeOffsetQ α))) (k.isLt.trans_le hM) (h₃ k α),
    fun α β ↦ holds_expChecked (holds_mul (holds_mul hv (holds_ratBox (nodeOffsetQ α)))
      (holds_ratBox (nodeOffsetQ β))) (h₄ α β)⟩

#print axioms exp_grid_phaseSpan
#print axioms GridExpLookupSpan.valid_of_replay
end MathProofs.SequentialRobustLearning
