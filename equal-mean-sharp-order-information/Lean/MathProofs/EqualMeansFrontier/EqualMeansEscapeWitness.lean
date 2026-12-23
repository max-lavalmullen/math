import MathProofs.EqualMeansFrontier.EqualMeansSharpEscapeRate
namespace OrderValue
noncomputable section

/-- The escaping-mean constant is exactly the limiting mass of the explicit
rare-spike family, with a linear finite-spike correction. -/
theorem equal_sharp_escape_witness_identity {ε : ℝ} (hε : 0<ε) :
    ε*emSpike equalFrontierC ε=equalSharpEscapeMass+ε*emBeta equalFrontierC := by
  unfold emSpike emQ equalSharpEscapeMass emBeta emB
  field_simp [hε.ne']
  <;> ring

#print axioms equal_sharp_escape_witness_identity
end
end OrderValue
