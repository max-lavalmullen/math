import MathProofs.SequentialDyadicCachedReplay

/-! Exact guards for the three unary-axis tables of the cached checker. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 600000

def cachedTimeA (A : DyadicBox) (p : TimeNode) : Option DyadicBox :=
  let X := A.mul (timeBox p)
  expChecked (((X.mul X).neg).divInt 2)

def cachedObsZ (q : ObsNode) : Option DyadicBox :=
  let X := obsBox q
  (expChecked (((X.mul X).neg).divInt 2)).map (fun D ↦ gaussianNormBox.mul D)

def cachedTimeB (B : DyadicBox) (p : TimeNode) : Option DyadicBox :=
  let X := B.mul (timeBox p)
  expChecked ((X.mul X).divInt 2)

theorem cachedTimeA_sound {A R : DyadicBox} {a : ℝ} (ha : A.Holds a) (p : TimeNode)
    (he : cachedTimeA A p = some R) : R.Holds (Real.exp (-(a*quadTime p)^2/2)) := by
  have hT : (timeBox p).Holds (quadTime p) := by
    simpa [quadTime,timeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 112 p)
  have H := holds_mul ha hT
  have h := holds_divInt (holds_neg (holds_mul H H)) (d := 2) (by decide)
  simpa only [Int.cast_ofNat,pow_two] using holds_expChecked h he

theorem cachedObsZ_sound (q : ObsNode) {R : DyadicBox}
    (he : cachedObsZ q = some R) : R.Holds (phi (quadObs q)) := by
  have hZ : (obsBox q).Holds (quadObs q) := by
    simpa [quadObs,obsBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 14 128 q)
  let T := ((obsBox q).mul (obsBox q)).neg.divInt 2
  cases h : expChecked T with
  | none => have h0 : (expChecked T).map _ = some R := he; simp [h] at h0
  | some Y =>
    have h0 : (expChecked T).map _ = some R := he
    have hR : gaussianNormBox.mul Y = R := Option.some.inj (by simpa [h] using h0)
    rw [←hR]
    have hF := holds_divInt (holds_neg (holds_mul hZ hZ)) (d := 2) (by decide)
    have H := holds_mul holds_gaussianNormBox (holds_expChecked hF h)
    simpa only [Int.cast_ofNat,phi,pow_two,div_eq_mul_inv,mul_comm] using H

theorem cachedTimeB_sound {B R : DyadicBox} {b : ℝ} (hb : B.Holds b) (p : TimeNode)
    (he : cachedTimeB B p = some R) : R.Holds (Real.exp (b^2*(quadTime p)^2/2)) := by
  have hT : (timeBox p).Holds (quadTime p) := by
    simpa [quadTime,timeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 112 p)
  have H := holds_mul hb hT
  have h := holds_divInt (holds_mul H H) (d := 2) (by decide)
  have hR := holds_expChecked h he
  convert hR using 2
  · push_cast
    ring

theorem AppendixLookup.valid_of_replay {E : AppendixLookup} {A B : DyadicBox} {a b : ℝ}
    (ha : A.Holds a) (hb : B.Holds b)
    (h₁ : E.positiveA.Valid a) (h₂ : E.negativeA.Valid (-a))
    (h₃ : E.positiveB.Valid b) (h₄ : E.negativeB.Valid (-b))
    (h₅ : ∀ p, cachedTimeA A p = some (E.timeA p)) (h₆ : ∀ q, cachedObsZ q = some (E.obsZ q))
    (h₇ : ∀ p, cachedTimeB B p = some (E.timeB p)) : E.Valid a b :=
  ⟨h₁,h₂,h₃,h₄,fun p ↦ cachedTimeA_sound ha p (h₅ p),fun q ↦ cachedObsZ_sound q (h₆ q),
    fun p ↦ cachedTimeB_sound hb p (h₇ p)⟩

#print axioms AppendixLookup.valid_of_replay
end MathProofs.SequentialRobustLearning
