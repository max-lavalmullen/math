import MathProofs.SequentialDyadicFactoring

/-! Four small lookup tables take the place of millions of independent
exponential evaluations on each parameter box. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 800000

abbrev PanelOffset := Fin 10 × Bool

structure GridExpLookup where
  coarse : Fin 112 → Fin 128 → DyadicBox
  timeToOffset : Fin 112 → PanelOffset → DyadicBox
  observationToOffset : Fin 128 → PanelOffset → DyadicBox
  offsets : PanelOffset → PanelOffset → DyadicBox

noncomputable def gridPhaseScale (c : ℝ) := (14:ℝ)*c/(112*128)

def GridExpLookup.Valid (E : GridExpLookup) (c : ℝ) : Prop :=
  let v := gridPhaseScale c
  (∀ j k, (E.coarse j k).Holds ((Real.exp (v*(j:ℕ)))^(k:ℕ))) ∧
    (∀ j β, (E.timeToOffset j β).Holds ((Real.exp (v*nodeOffsetQ β))^(j:ℕ))) ∧
    (∀ k α, (E.observationToOffset k α).Holds ((Real.exp (v*nodeOffsetQ α))^(k:ℕ))) ∧
    (∀ α β, (E.offsets α β).Holds (Real.exp (v*nodeOffsetQ α*nodeOffsetQ β)))

def GridExpLookup.eval (E : GridExpLookup) (p : TimeNode) (q : ObsNode) : DyadicBox :=
  (((E.coarse p.1 q.1).mul (E.timeToOffset p.1 q.2)).mul (E.observationToOffset q.1 p.2)).mul
    (E.offsets p.2 q.2)

theorem GridExpLookup.eval_sound {E : GridExpLookup} {c : ℝ} (h : E.Valid c) (p : TimeNode) (q : ObsNode) :
    (E.eval p q).Holds (Real.exp (c*compositeNode 0 1 112 p*compositeNode 0 14 128 q)) := by
  rw [exp_actual_grid_phase]
  exact holds_mul (holds_mul (holds_mul (h.1 p.1 q.1) (h.2.1 p.1 q.2)) (h.2.2.1 q.1 p.2)) (h.2.2.2 p.2 q.2)

def powExpChecked (B : DyadicBox) (n : ℕ) : Option DyadicBox :=
  (expChecked B).map (fun E ↦ E.powFuel n 7)

theorem powExpChecked_sound {B E : DyadicBox} {x : ℝ} {n : ℕ}
    (hx : B.Holds x) (hn : n < 128) (h : powExpChecked B n = some E) :
    E.Holds ((Real.exp x)^n) := by
  cases h0 : expChecked B with
  | none => simp [powExpChecked,h0] at h
  | some Y =>
    have he : Y.powFuel n 7 = E := by simpa [powExpChecked,h0] using h
    rw [←he]
    exact holds_powFuel (holds_expChecked hx h0) n 7 hn

def gridScaleBox (C : DyadicBox) : DyadicBox := (ratio 14 (112*128)).mul C

theorem gridScaleBox_sound {C : DyadicBox} {c : ℝ} (h : C.Holds c) :
    (gridScaleBox C).Holds (gridPhaseScale c) := by
  have h₀ := holds_ratio 14 (112*128) (by norm_num)
  convert holds_mul h₀ h using 1
  unfold gridPhaseScale
  norm_num
  ring

def castNatBox (n : ℕ) : DyadicBox := integer (n:ℤ)

theorem holds_castNatBox (n : ℕ) : (castNatBox n).Holds (n:ℝ) := by
  simpa [castNatBox] using holds_integer (n:ℤ)

def gridCoarse (C : DyadicBox) (j : Fin 112) (k : Fin 128) : Option DyadicBox :=
  powExpChecked ((gridScaleBox C).mul (castNatBox j)) k

def gridTimeToOffset (C : DyadicBox) (j : Fin 112) (β : PanelOffset) : Option DyadicBox :=
  powExpChecked ((gridScaleBox C).mul (ratBox (nodeOffsetQ β))) j

def gridObsToOffset (C : DyadicBox) (k : Fin 128) (α : PanelOffset) : Option DyadicBox :=
  powExpChecked ((gridScaleBox C).mul (ratBox (nodeOffsetQ α))) k

def gridOffsetPair (C : DyadicBox) (α β : PanelOffset) : Option DyadicBox :=
  expChecked (((gridScaleBox C).mul (ratBox (nodeOffsetQ α))).mul (ratBox (nodeOffsetQ β)))

theorem GridExpLookup.valid_of_replay {E : GridExpLookup} {C : DyadicBox} {c : ℝ}
    (hc : C.Holds c)
    (h₁ : ∀ j k, gridCoarse C j k = some (E.coarse j k))
    (h₂ : ∀ j β, gridTimeToOffset C j β = some (E.timeToOffset j β))
    (h₃ : ∀ k α, gridObsToOffset C k α = some (E.observationToOffset k α))
    (h₄ : ∀ α β, gridOffsetPair C α β = some (E.offsets α β)) : E.Valid c := by
  have hv := gridScaleBox_sound hc
  exact ⟨fun j k ↦ powExpChecked_sound (holds_mul hv (holds_castNatBox j)) k.isLt (h₁ j k),
    fun j β ↦ powExpChecked_sound (holds_mul hv (holds_ratBox (nodeOffsetQ β))) (by omega) (h₂ j β),
    fun k α ↦ powExpChecked_sound (holds_mul hv (holds_ratBox (nodeOffsetQ α))) k.isLt (h₃ k α),
    fun α β ↦ holds_expChecked (holds_mul (holds_mul hv (holds_ratBox (nodeOffsetQ α)))
      (holds_ratBox (nodeOffsetQ β))) (h₄ α β)⟩

#print axioms GridExpLookup.eval_sound
#print axioms GridExpLookup.valid_of_replay
end MathProofs.SequentialRobustLearning
