import MathProofs.OrderValueSharpGlobal.Core.FastProduct
import MathProofs.OrderValueSharpGlobal.Core.FastDivision2
import MathProofs.OrderValueSharpGlobal.Core.MultiExpr

namespace SharpIntervals
def isZero (a : B) : Bool := decide (a.lo=0) && decide (a.hi=0)
theorem isZero_eq {a : B} (h : isZero a = true) : a = (⟨0,0⟩ : B) := by
  simp only [isZero,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases a with ⟨l,u⟩
  rcases h with ⟨h,j⟩
  simp only at h j
  subst l u
  rfl
def mulZeroFast (a b : B) : B :=
  if isZero a || isZero b then ⟨0,0⟩ else mulFast a b
theorem mulZeroFast_eq (a b : B) : mulZeroFast a b = mul a b := by
  unfold mulZeroFast
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with h|h
    · rw [isZero_eq h]
      simp [mul,lo4,hi4,OrderValueDyadic.up,Q]
    · rw [isZero_eq h]
      simp [mul,lo4,hi4,OrderValueDyadic.up,Q]
  · exact mulFast_eq a b
def mmulFast (a b : MDBand) : MDBand :=
  ⟨mulZeroFast a.v b.v,fun i=>add (mulZeroFast a.v (b.d i)) (mulZeroFast (a.d i) b.v)⟩
def minvFast (a : MDBand) : MDBand :=
  let v := divFast kOne a.v
  ⟨v,fun i=>mulZeroFast (mulZeroFast (neg (a.d i)) v) v⟩
def mdivFast (a b : MDBand) : MDBand := mmulFast a (minvFast b)
theorem mmulFast_eq (a b : MDBand) : mmulFast a b = mmul a b := by
  simp only [mmulFast,mmul,mulZeroFast_eq]
theorem minvFast_eq (a : MDBand) : minvFast a = minv a := by
  simp only [minvFast,minv,mulZeroFast_eq,divFast_eq]
theorem mdivFast_eq (a b : MDBand) : mdivFast a b = mdiv a b := by
  simp only [mdivFast,mdiv,mmulFast_eq,minvFast_eq]
#print axioms mulZeroFast_eq
#print axioms mdivFast_eq
end SharpIntervals
