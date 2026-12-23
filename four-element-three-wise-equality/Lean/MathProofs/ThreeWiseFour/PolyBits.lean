import Mathlib
import MathProofs.CorrelationGapFiniteLowMassCore

namespace MathProofs.ThreeWiseFour.Bits
open scoped BigOperators
noncomputable section
open CorrelationGapFinite (expect marginal bit empty Admissible HasMarginals dirac single union inter included
  expect_add expect_dirac)
abbrev E := Fin 4
abbrev Bundle := CorrelationGapFinite.Bundle E
abbrev Law := CorrelationGapFinite.Law E
def relabelBundle (e : Equiv.Perm E) : Equiv.Perm Bundle where
  toFun S := fun i => S (e i)
  invFun S := fun i => S (e.symm i)
  left_inv S := by funext i; simp
  right_inv S := by funext i; simp

def relabelLaw (e : Equiv.Perm E) (p : Law) : Law :=
  fun S => p ((relabelBundle e).symm S)

def relabelObjective (e : Equiv.Perm E) (f : Bundle → ℝ) : Bundle → ℝ :=
  fun S => f ((relabelBundle e).symm S)

theorem relabel_expect (e : Equiv.Perm E) (p : Law) (f : Bundle → ℝ) :
    expect (relabelLaw e p) (relabelObjective e f) = expect p f := by
  exact (relabelBundle e).symm.sum_comp (fun S => p S * f S)

theorem relabel_marginal (e : Equiv.Perm E) (p : Law) (i : E) :
    marginal (relabelLaw e p) i = marginal p (e i) := by
  have he (S : Bundle) : bit (S i) =
      relabelObjective e (fun T => bit (T (e i))) S := by
    simp [relabelObjective, relabelBundle]
  unfold marginal
  simp_rw [he]
  exact relabel_expect e p _

def decodedBundle (a : Fin 16) : Bundle := fun i => Nat.testBit a.val i.val

def encodeNat (S : Bundle) : ℕ :=
  S 0 |>.toNat |>.add (2 * (S 1).toNat + 4 * (S 2).toNat + 8 * (S 3).toNat)

def encBundle (S : Bundle) : Fin 16 :=
  ⟨encodeNat S, by
    cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2 : S 2 <;> cases h3 : S 3 <;>
      simp [encodeNat, h0, h1, h2, h3]⟩
theorem uncoded_coded (S : Bundle) : decodedBundle (encBundle S) = S := by
  funext j
  fin_cases j <;>
    cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2 : S 2 <;> cases h3 : S 3 <;>
      simp [decodedBundle, encBundle, encodeNat, h0, h1, h2, h3, Nat.testBit]

theorem coded_uncoded : ∀ s : Fin 16, encBundle (decodedBundle s) = s := by
  decide +kernel

def codec : Bundle ≃ Fin 16 where
  toFun := encBundle
  invFun := decodedBundle
  left_inv := uncoded_coded
  right_inv := coded_uncoded

theorem codec_sum (f : Bundle → ℚ) : (∑ S, f S) = ∑ m : Fin 16, f (decodedBundle m) :=
  (Equiv.sum_comp codec.symm f).symm

def moveMask (σ : E → E) (m : Fin 16) : Fin 16 :=
  encBundle (fun i => decodedBundle m (σ i))

theorem decode_moveMask (σ : Equiv.Perm E) (m : Fin 16) :
    decodedBundle (moveMask σ m) = relabelBundle σ (decodedBundle m) :=
  uncoded_coded _

theorem relabel_marginals (e : Equiv.Perm E) {p : Law} {x : E → ℝ}
    (hp : CorrelationGapFinite.HasMarginals p x) :
    CorrelationGapFinite.HasMarginals (relabelLaw e p) (x ∘ e) := by
  constructor
  · intro S
    exact hp.nonneg _
  · exact ((relabelBundle e).symm.sum_comp p).trans hp.mass
  · intro i
    rw [relabel_marginal,hp.first]
    rfl

#print axioms uncoded_coded
#print axioms relabel_marginals
end
end MathProofs.ThreeWiseFour.Bits
