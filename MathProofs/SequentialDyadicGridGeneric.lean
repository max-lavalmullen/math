import MathProofs.SequentialDyadicLookup

/-! The cached bilinear phase identity is independent of the two panel counts. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 800000

noncomputable def phaseScaleN (n m : ℕ) (c : ℝ) : ℝ := (14:ℝ)*c/((n:ℝ)*m)

theorem exp_grid_phaseN {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (c : ℝ)
    (p : QNode n) (q : QNode m) :
    Real.exp (c*compositeNode 0 1 n p*compositeNode 0 14 m q) =
      let v := phaseScaleN n m c
      let α := (nodeOffsetQ p.2 : ℝ)
      let β := (nodeOffsetQ q.2 : ℝ)
      Real.exp (v*(p.1:ℕ))^(q.1:ℕ) * Real.exp (v*β)^(p.1:ℕ) *
        Real.exp (v*α)^(q.1:ℕ) * Real.exp (v*α*β) := by
  have hp := quadNode_real_as_offset 1 n p
  have hq := quadNode_real_as_offset 14 m q
  norm_num at hp hq
  rw [hp,hq]
  have h := exp_bilinear_phase (phaseScaleN n m c) (nodeOffsetQ p.2) (nodeOffsetQ q.2) p.1 q.1
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  convert h using 2
  unfold phaseScaleN
  field_simp [hn',hm'] <;> ring

structure GridExpLookupN (n m : ℕ) where
  coarse : Fin n → Fin m → DyadicBox
  timeToOffset : Fin n → PanelOffset → DyadicBox
  observationToOffset : Fin m → PanelOffset → DyadicBox
  offsets : PanelOffset → PanelOffset → DyadicBox

def GridExpLookupN.Valid {n m : ℕ} (E : GridExpLookupN n m) (c : ℝ) : Prop :=
  let v := phaseScaleN n m c
  (∀ j k, (E.coarse j k).Holds ((Real.exp (v*(j:ℕ)))^(k:ℕ))) ∧
    (∀ j β, (E.timeToOffset j β).Holds ((Real.exp (v*nodeOffsetQ β))^(j:ℕ))) ∧
    (∀ k α, (E.observationToOffset k α).Holds ((Real.exp (v*nodeOffsetQ α))^(k:ℕ))) ∧
    (∀ α β, (E.offsets α β).Holds (Real.exp (v*nodeOffsetQ α*nodeOffsetQ β)))

def GridExpLookupN.eval {n m : ℕ} (E : GridExpLookupN n m) (p : QNode n) (q : QNode m) : DyadicBox :=
  (((E.coarse p.1 q.1).mul (E.timeToOffset p.1 q.2)).mul (E.observationToOffset q.1 p.2)).mul
    (E.offsets p.2 q.2)

theorem GridExpLookupN.eval_sound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {E : GridExpLookupN n m} {c : ℝ} (h : E.Valid c) (p : QNode n) (q : QNode m) :
    (E.eval p q).Holds (Real.exp (c*compositeNode 0 1 n p*compositeNode 0 14 m q)) := by
  rw [exp_grid_phaseN hn hm]
  exact holds_mul (holds_mul (holds_mul (h.1 p.1 q.1) (h.2.1 p.1 q.2)) (h.2.2.1 q.1 p.2)) (h.2.2.2 p.2 q.2)

def gridScaleN (n m : ℕ) (C : DyadicBox) : DyadicBox := (ratio 14 (n*m : ℕ)).mul C

theorem gridScaleN_sound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {C : DyadicBox} {c : ℝ} (hc : C.Holds c) : (gridScaleN n m C).Holds (phaseScaleN n m c) := by
  have h := (holds_ratio 14 (n*m : ℕ) (by exact_mod_cast Nat.mul_pos hn hm))
  convert holds_mul h hc using 1
  unfold phaseScaleN
  push_cast
  ring

def gridCoarseN {n m : ℕ} (C : DyadicBox) (j : Fin n) (k : Fin m) : Option DyadicBox :=
  powExpChecked ((gridScaleN n m C).mul (castNatBox j)) k

def gridTimeToOffsetN {n : ℕ} (m : ℕ) (C : DyadicBox) (j : Fin n) (β : PanelOffset) : Option DyadicBox :=
  powExpChecked ((gridScaleN n m C).mul (ratBox (nodeOffsetQ β))) j

def gridObsToOffsetN {m : ℕ} (n : ℕ) (C : DyadicBox) (k : Fin m) (α : PanelOffset) : Option DyadicBox :=
  powExpChecked ((gridScaleN n m C).mul (ratBox (nodeOffsetQ α))) k

def gridOffsetPairN (n m : ℕ) (C : DyadicBox) (α β : PanelOffset) : Option DyadicBox :=
  expChecked (((gridScaleN n m C).mul (ratBox (nodeOffsetQ α))).mul (ratBox (nodeOffsetQ β)))

theorem GridExpLookupN.valid_of_replay {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : n ≤ 128) (hM : m ≤ 128) {E : GridExpLookupN n m} {C : DyadicBox} {c : ℝ}
    (hc : C.Holds c)
    (h₁ : ∀ j k, gridCoarseN C j k = some (E.coarse j k))
    (h₂ : ∀ j β, gridTimeToOffsetN m C j β = some (E.timeToOffset j β))
    (h₃ : ∀ k α, gridObsToOffsetN n C k α = some (E.observationToOffset k α))
    (h₄ : ∀ α β, gridOffsetPairN n m C α β = some (E.offsets α β)) : E.Valid c := by
  have hv := gridScaleN_sound hn hm hc
  exact ⟨fun j k ↦ powExpChecked_sound (holds_mul hv (holds_castNatBox j)) (k.isLt.trans_le hM) (h₁ j k),
    fun j β ↦ powExpChecked_sound (holds_mul hv (holds_ratBox (nodeOffsetQ β))) (j.isLt.trans_le hN) (h₂ j β),
    fun k α ↦ powExpChecked_sound (holds_mul hv (holds_ratBox (nodeOffsetQ α))) (k.isLt.trans_le hM) (h₃ k α),
    fun α β ↦ holds_expChecked (holds_mul (holds_mul hv (holds_ratBox (nodeOffsetQ α)))
      (holds_ratBox (nodeOffsetQ β))) (h₄ α β)⟩

#print axioms exp_grid_phaseN
#print axioms GridExpLookupN.valid_of_replay
end MathProofs.SequentialRobustLearning
