import MathProofs.DecisionDispatchIIDBinary
import MathProofs.DecisionDispatchStrictBend
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Strict advantage of favorable pairwise dependence over the uniform IID
benchmark for every n≥4 and all less-than-half-correct symmetric channels. -/
theorem strict_dependence_gain (r d:ℝ) (hn:4≤Fintype.card J) (hr:0≤r) (hd:0≤d)
    (mass:d+(Fintype.card J:ℝ)*r=1) (hq:d+r<1/2)
    (z:(J→Bool)×(J→Bool)) (hz:admissiblePair factSquare (Fintype.card J:ℝ) z)
    (maximal:∀ z':(J→Bool)×(J→Bool),admissiblePair factSquare (Fintype.card J:ℝ) z'→
      chordScore factSquare (factScore r d) (Fintype.card J:ℝ) z'≤
      chordScore factSquare (factScore r d) (Fintype.card J:ℝ) z):
    iidSlice (J:=J) r d < chordScore factSquare (factScore r d) (Fintype.card J:ℝ) z := by
  have pos:∀ (x:J→Bool),0<uniformFacts x:=by intro x;unfold uniformFacts;positivity
  have M:∑ x:J→Bool,uniformFacts x*factSquare x=(Fintype.card J:ℝ):=by
    have A:=signed_second uniformFacts (fun (x:J→Bool) i=>x i) (fun _=>1)
      (fun _=>Or.inl rfl) uniform_facts_pair
    simpa [factSquare,factMagnitude] using A
  have high:∃ x:J→Bool,(Fintype.card J:ℝ)<factSquare x:=by
    refine ⟨fun _=>true,?_⟩
    have N:4≤(Fintype.card J:ℝ):=by exact_mod_cast hn
    simp [factSquare,factMagnitude,bitSign]
    nlinarith
  exact strict_chord_unless_affine factSquare (factScore r d) uniformFacts _ _ pos uniform_facts_sum M high maximal
    (facts_not_affine r d hn hr hd mass hq _)
#print axioms strict_dependence_gain
end
end DecisionDispatch
