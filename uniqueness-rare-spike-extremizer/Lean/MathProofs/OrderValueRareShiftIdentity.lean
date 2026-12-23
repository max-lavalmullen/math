import MathProofs.OrderValueRareShiftRational

namespace OrderValue
noncomputable section

def shiftDiv (q e : ℝ) : ℝ := 6-2*q-2*e+e*q
def shiftMean (q e : ℝ) : ℝ := (4-4*q+4*e*q-e^2*q)/shiftDiv q e
def shiftShoulderMean (q e : ℝ) : ℝ := (4-e*q)/shiftDiv q e
def shiftShoulderHigh (q e : ℝ) : ℝ := 1+(shiftMean q e-e)/2

lemma shifted_balance_plane (q e : ℝ) (nz : shiftDiv q e ≠ 0) :
    shiftMean q e+(2-e)*shiftShoulderMean q e=2 ∧
    (1-q)*shiftMean q e+q*shiftShoulderHigh q e=shiftShoulderMean q e := by
  simp only [shiftShoulderHigh,shiftMean,shiftShoulderMean]
  constructor <;> field_simp [nz] <;> unfold shiftDiv <;> ring

def shiftHidden (q e : ℝ) : ℝ :=
  (shiftMean q e + (1-e)*(1+q*(shiftMean q e-e)/4)+shiftShoulderHigh q e+1)/3
def shiftRevealed (q e : ℝ) : ℝ :=
  shiftHidden q e+(q*(shiftMean q e-e)/2+1-shiftShoulderMean q e)/6

lemma shifted_balance_ratio_identity (q e : ℝ)
    (nz : shiftDiv q e≠0) (L : shiftPolyL q e≠0) (K : 25-11*q-2*q^2≠0) :
    shiftHidden q e/shiftRevealed q e-(24-11*q-q^2)/(25-11*q-2*q^2) =
      e*((1-q)*shiftPolyU q e/((25-11*q-2*q^2)*shiftPolyL q e)) := by
  have R : shiftRevealed q e=shiftPolyL q e/(6*shiftDiv q e) := by
    simp only [shiftRevealed,shiftHidden,shiftShoulderHigh,shiftMean,shiftShoulderMean,shiftPolyL]
    field_simp [nz]
    unfold shiftDiv
    ring
  rw [R]
  simp only [shiftHidden,shiftShoulderHigh,shiftMean,shiftPolyU]
  field_simp [L,K,nz]
  unfold shiftPolyL shiftDiv
  ring

#print axioms shifted_balance_plane
#print axioms shifted_balance_ratio_identity
end
end OrderValue
