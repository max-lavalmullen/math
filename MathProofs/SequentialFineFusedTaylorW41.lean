import MathProofs.SequentialFineScalarTaylorW41
import Mathlib.Data.Int.DivMod
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1600000

theorem ceilQuot_ceilQuot_w41 (x n d : ℤ) (hn : 0 ≤ n) :
    ceilQuot (ceilQuot x n) d = ceilQuot x (n*d) := by
  unfold ceilQuot
  rw [neg_neg,Int.ediv_ediv_eq_ediv_mul _ hn]

def fusedTaylorLowerW41 (r : ℤ) : ℕ → ℤ × ℤ
  | 0 => (scale,scale)
  | 1 => (r,scale+r)
  | n+2 =>
    let p := fusedTaylorLowerW41 r (n+1)
    let t := (p.1*r)/(scale*((n+2:ℕ):ℤ))
    (t,p.2+t)

def fusedTaylorUpperW41 (r : ℤ) : ℕ → ℤ × ℤ
  | 0 => (scale,scale)
  | 1 => (r,scale+r)
  | n+2 =>
    let p := fusedTaylorUpperW41 r (n+1)
    let t := ceilQuot (p.1*r) (scale*((n+2:ℕ):ℤ))
    (t,p.2+t)

theorem fusedTaylorLower_eq_w41 (r : ℤ) (n : ℕ) :
    fusedTaylorLowerW41 r n = scalarTaylorLowerW41 r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      simp [fusedTaylorLowerW41,scalarTaylorLowerW41,Int.mul_comm scale r, scale_pos.ne']
    | succ n =>
      have h : (n:ℤ)+1+1 = (n:ℤ)+2 := by ring
      simp [fusedTaylorLowerW41,scalarTaylorLowerW41,ih,Int.ediv_ediv_eq_ediv_mul _ scale_pos.le,h]

theorem fusedTaylorUpper_eq_w41 (r : ℤ) (n : ℕ) :
    fusedTaylorUpperW41 r n = scalarTaylorUpperW41 r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      have h : ceilQuot (scale*r) scale = r := by
        unfold ceilQuot
        rw [show -(scale*r) = (-r)*scale by ring,Int.mul_ediv_cancel _ scale_pos.ne',neg_neg]
      change (r,scale+r) =
        (ceilQuot (ceilQuot (scale*r) scale) 1,scale+ceilQuot (ceilQuot (scale*r) scale) 1)
      rw [h]
      simp [ceilQuot]
    | succ n =>
      have h : (n:ℤ)+1+1 = (n:ℤ)+2 := by ring
      simp [fusedTaylorUpperW41,scalarTaylorUpperW41,ih,ceilQuot_ceilQuot_w41 _ _ _ scale_pos.le,h]

def fineExpFusedPointW41 (n : ℤ) : Option DyadicBox := do
  let S ← latticeEvalFastW37 (n/fineStepW38)
  let j := n%fineStepW38
  let D : DyadicBox := ⟨(fusedTaylorLowerW41 j 4).2,(fusedTaylorUpperW41 j 4).2⟩
  pure (S.mul (D.add fineSlackW38))

theorem fineExpFusedPoint_eq_w41 (n : ℤ) : fineExpFusedPointW41 n = fineExpScalarPointW41 n := by
  simp [fineExpFusedPointW41,fineExpScalarPointW41,directScalarTaylorBoxW41,
    fusedTaylorLower_eq_w41,fusedTaylorUpper_eq_w41]

def fineExpFusedW41 (A : DyadicBox) : Option DyadicBox := do
  let L ← fineExpFusedPointW41 A.lo
  let R ← fineExpFusedPointW41 A.hi
  pure ⟨L.lo,R.hi⟩

theorem fineExpFused_eq_w41 : fineExpFusedW41 = fineExpW38 := by
  rw [←fineExpScalar_eq_w41]
  funext A
  simp only [fineExpFusedW41,fineExpScalarW41,fineExpFusedPoint_eq_w41]

#print axioms fineExpFused_eq_w41
end MathProofs.SequentialRobustLearning
