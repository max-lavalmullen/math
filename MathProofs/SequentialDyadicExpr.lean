import MathProofs.SequentialDyadicExp

/-! A guarded real expression interpreter. Successful output transports to the
exact mathematical interpretation, independently of how a certificate is proposed. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 800000

def gaussianNormBox : DyadicBox :=
  (ratio 3989422804014326 (10^16)).hull (ratio 3989422804014328 (10^16))

theorem holds_gaussianNormBox : gaussianNormBox.Holds ((Real.sqrt (2*Real.pi))⁻¹) := by
  have h := gaussianNormalizer_rational_bounds
  refine holds_hull_between (holds_ratio _ _ (by norm_num)) (holds_ratio _ _ (by norm_num)) ?_ ?_
  · norm_num at h ⊢
    exact h.1.le
  · norm_num at h ⊢
    exact h.2.le

inductive DExpr where
  | var (i : ℕ)
  | lit (n : ℤ)
  | normer
  | add (p q : DExpr)
  | neg (p : DExpr)
  | mul (p q : DExpr)
  | sqr (p : DExpr)
  | divInt (p : DExpr) (n : ℤ)
  | divPos (p q : DExpr)
  | exp (p : DExpr)
  | bind (i : ℕ) (p q : DExpr)
  deriving Repr

namespace DExpr

def replace {α : Type} (ρ : ℕ → α) (i : ℕ) (x : α) : ℕ → α :=
  fun j ↦ if j=i then x else ρ j

def lift1 {α β : Type} (f : α → β) (a : Option α) : Option β := a.map f

def lift2 {α β κ : Type} (f : α → β → κ) (a : Option α) (b : Option β) : Option κ :=
  do let x ← a; let y ← b; pure (f x y)

def Eval (ρ : ℕ → DyadicBox) : DExpr → Option DyadicBox
  | .var i => some (ρ i)
  | .lit n => some (integer n)
  | .normer => some gaussianNormBox
  | .add p q => lift2 DyadicBox.add (Eval ρ p) (Eval ρ q)
  | .neg p => lift1 DyadicBox.neg (Eval ρ p)
  | .mul p q => lift2 DyadicBox.mul (Eval ρ p) (Eval ρ q)
  | .sqr p => lift1 (fun a ↦ a.mul a) (Eval ρ p)
  | .divInt p n => if 0 < n then lift1 (fun a ↦ a.divInt n) (Eval ρ p) else none
  | .divPos p q => do
      let a ← Eval ρ p
      let b ← Eval ρ q
      if 0 < b.lo then some (a.divPos b) else none
  | .exp p => (Eval ρ p).bind expChecked
  | .bind i p q => (Eval ρ p).bind (fun a ↦ Eval (replace ρ i a) q)

noncomputable def Denote (ρ : ℕ → ℝ) : DExpr → ℝ
  | .var i => ρ i
  | .lit n => (n:ℝ)
  | .normer => (Real.sqrt (2*Real.pi))⁻¹
  | .add p q => Denote ρ p + Denote ρ q
  | .neg p => -(Denote ρ p)
  | .mul p q => Denote ρ p * Denote ρ q
  | .sqr p => (Denote ρ p)^2
  | .divInt p n => Denote ρ p / (n:ℝ)
  | .divPos p q => Denote ρ p / Denote ρ q
  | .exp p => Real.exp (Denote ρ p)
  | .bind i p q => Denote (replace ρ i (Denote ρ p)) q

private theorem from_lift1 {f : DyadicBox → DyadicBox} {a : Option DyadicBox} {z : DyadicBox}
    (h : lift1 f a = some z) : ∃ x, a = some x ∧ f x = z := by
  cases a with
  | none => simp [lift1] at h
  | some x => exact ⟨x,rfl,Option.some.inj h⟩

private theorem from_lift2 {f : DyadicBox → DyadicBox → DyadicBox}
    {a b : Option DyadicBox} {z : DyadicBox}
    (h : lift2 f a b = some z) : ∃ x y, a = some x ∧ b = some y ∧ f x y = z := by
  cases a <;> cases b <;> simp [lift2] at h ⊢
  exact h

private theorem from_bind {f : DyadicBox → Option DyadicBox} {a : Option DyadicBox} {z : DyadicBox}
    (h : a.bind f = some z) : ∃ x, a = some x ∧ f x = some z := by
  cases a with
  | none => simp at h
  | some x => exact ⟨x,rfl,h⟩

theorem eval_sound (p : DExpr) {ρ : ℕ → DyadicBox} {σ : ℕ → ℝ} {z : DyadicBox}
    (hρ : ∀ i, (ρ i).Holds (σ i)) (h : Eval ρ p = some z) :
    z.Holds (Denote σ p) := by
  induction p generalizing ρ σ z with
  | var i =>
      simpa only [Denote,Option.some.inj h] using hρ i
  | lit n =>
      simpa only [Denote,Option.some.inj h] using holds_integer n
  | normer =>
      simpa only [Denote,Option.some.inj h] using holds_gaussianNormBox
  | add p q hp hq =>
      obtain ⟨a,b,ha,hb,rfl⟩ := from_lift2 h
      exact holds_add (hp hρ ha) (hq hρ hb)
  | neg p hp =>
      obtain ⟨a,ha,rfl⟩ := from_lift1 h
      exact holds_neg (hp hρ ha)
  | mul p q hp hq =>
      obtain ⟨a,b,ha,hb,rfl⟩ := from_lift2 h
      exact holds_mul (hp hρ ha) (hq hρ hb)
  | sqr p hp =>
      obtain ⟨a,ha,rfl⟩ := from_lift1 h
      simpa only [Denote,pow_two] using holds_mul (hp hρ ha) (hp hρ ha)
  | divInt p n hp =>
      simp only [Eval] at h
      split at h
      next hN =>
        obtain ⟨a,ha,rfl⟩ := from_lift1 h
        exact holds_divInt (hp hρ ha) hN
      next => simp at h
  | divPos p q hp hq =>
      simp only [Eval] at h
      obtain ⟨a,ha,h⟩ := from_bind h
      obtain ⟨b,hb,h⟩ := from_bind h
      split at h
      next hB =>
        cases Option.some.inj h
        exact holds_divPos (hp hρ ha) (hq hρ hb) hB
      next => simp at h
  | exp p hp =>
      obtain ⟨a,ha,h⟩ := from_bind h
      exact holds_expChecked (hp hρ ha) h
  | bind i p q hp hq =>
      obtain ⟨a,ha,hq'⟩ := from_bind h
      apply hq (ρ := replace ρ i a) (σ := replace σ i (Denote σ p)) _ hq'
      intro j
      by_cases e : j=i
      · simpa only [replace,if_pos e] using hp hρ ha
      · simpa only [replace,if_neg e] using hρ j

#print axioms holds_gaussianNormBox
#print axioms eval_sound
end DExpr
end MathProofs.SequentialRobustLearning
