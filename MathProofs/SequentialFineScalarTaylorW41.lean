import MathProofs.SequentialDyadicFineResidualW38
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1800000

theorem ordered_of_holds_w41 {A : DyadicBox} {a : ℝ} (h : A.Holds a) : A.lo ≤ A.hi := by
  have h' := h.1.trans h.2
  unfold lower upper at h'
  exact_mod_cast ((div_le_div_iff_of_pos_right scaleR_pos).mp h')

theorem mul_nonnegative_point_w41 (A : DyadicBox) (r : ℤ) (ha : A.lo ≤ A.hi) (hr : 0 ≤ r) :
    A.mul (point r) = ⟨A.lo*r/scale,ceilQuot (A.hi*r) scale⟩ := by
  have h := mul_le_mul_of_nonneg_right ha hr
  unfold DyadicBox.mul point min4 max4
  simp [min_eq_left h,max_eq_right h]

def scalarTaylorLowerW41 (r : ℤ) : ℕ → ℤ × ℤ
  | 0 => (scale,scale)
  | n+1 =>
    let p := scalarTaylorLowerW41 r n
    let t := (p.1*r/scale)/((n+1:ℕ):ℤ)
    (t,p.2+t)

def scalarTaylorUpperW41 (r : ℤ) : ℕ → ℤ × ℤ
  | 0 => (scale,scale)
  | n+1 =>
    let p := scalarTaylorUpperW41 r n
    let t := ceilQuot (ceilQuot (p.1*r) scale) ((n+1:ℕ):ℤ)
    (t,p.2+t)

theorem scalarTaylor_pair_w41 (r : ℤ) (hr : 0 ≤ r) (n : ℕ) :
    taylorPair (point r) n =
    (⟨(scalarTaylorLowerW41 r n).1,(scalarTaylorUpperW41 r n).1⟩,
     ⟨(scalarTaylorLowerW41 r n).2,(scalarTaylorUpperW41 r n).2⟩) := by
  induction n with
  | zero => simp [taylorPair,scalarTaylorLowerW41,scalarTaylorUpperW41,integer,point]
  | succ n ih =>
    have ho := ordered_of_holds_w41 (holds_taylorPair (holds_point r) n).1
    rw [taylorPair, mul_nonnegative_point_w41 _ _ ho hr, ih]
    rfl

def directScalarTaylorBoxW41 (r : ℤ) (n : ℕ) : DyadicBox :=
  ⟨(scalarTaylorLowerW41 r n).2,(scalarTaylorUpperW41 r n).2⟩

theorem directScalarTaylorBox_eq_w41 (r : ℤ) (hr : 0 ≤ r) (n : ℕ) :
    directScalarTaylorBoxW41 r n = (taylorPair (point r) n).2 :=
  (congrArg Prod.snd (scalarTaylor_pair_w41 r hr n)).symm

def fineExpScalarPointW41 (n : ℤ) : Option DyadicBox := do
  let S ← latticeEvalFastW37 (n/fineStepW38)
  pure (S.mul ((directScalarTaylorBoxW41 (n%fineStepW38) 4).add fineSlackW38))

theorem fineExpScalarPoint_eq_w41 (n : ℤ) : fineExpScalarPointW41 n = fineExpPointW38 n := by
  have hr : 0 ≤ n % fineStepW38 := Int.emod_nonneg n (by norm_num [fineStepW38])
  simp only [fineExpScalarPointW41,fineExpPointW38,directScalarTaylorBox_eq_w41 _ hr]

def fineExpScalarW41 (A : DyadicBox) : Option DyadicBox := do
  let L ← fineExpScalarPointW41 A.lo
  let R ← fineExpScalarPointW41 A.hi
  pure ⟨L.lo,R.hi⟩

theorem fineExpScalar_eq_w41 : fineExpScalarW41 = fineExpW38 := by
  funext A
  simp only [fineExpScalarW41,fineExpW38,fineExpScalarPoint_eq_w41]

#print axioms fineExpScalar_eq_w41
end MathProofs.SequentialRobustLearning
