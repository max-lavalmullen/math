import MathProofs.SequentialMemoLatticeW41Certified

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

theorem mul_of_nonnegative_w43 (A B : DyadicBox)
    (ha : 0 ≤ A.lo) (hao : A.lo ≤ A.hi) (hb : 0 ≤ B.lo) (hbo : B.lo ≤ B.hi) :
    A.mul B = ⟨A.lo*B.lo/scale, ceilQuot (A.hi*B.hi) scale⟩ := by
  have hb' : 0 ≤ B.hi := hb.trans hbo
  have h₁ := mul_le_mul_of_nonneg_left hbo ha
  have h₂ := mul_le_mul_of_nonneg_right hao hb
  have h₃ := mul_le_mul_of_nonneg_right hao hb'
  have h₄ := mul_le_mul_of_nonneg_left hbo (ha.trans hao)
  unfold mul min4 max4
  rw [min_eq_left h₁, min_eq_left h₄, min_eq_left h₂,
      max_eq_right h₁, max_eq_right h₄, max_eq_right h₃]

private theorem fusedTail_pos (r : ℤ) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ (fusedTaylorLowerW41 r n).1 ∧ scale ≤ (fusedTaylorLowerW41 r n).2 := by
  induction n with
  | zero => exact ⟨scale_pos.le,le_rfl⟩
  | succ n ih =>
    cases n with
    | zero =>
      simpa [fusedTaylorLowerW41] using hr
    | succ n =>
      change 0 ≤ (fusedTaylorLowerW41 r (n+1)).1*r/(scale*((n+2:ℕ):ℤ)) ∧
        scale ≤ (fusedTaylorLowerW41 r (n+1)).2 +
          (fusedTaylorLowerW41 r (n+1)).1*r/(scale*((n+2:ℕ):ℤ))
      have h : 0 ≤ (fusedTaylorLowerW41 r (n+1)).1*r/(scale*((n+2:ℕ):ℤ)) := Int.ediv_nonneg (mul_nonneg ih.1 hr) (mul_nonneg scale_pos.le (by positivity))
      exact ⟨h,ih.2.trans (le_add_of_nonneg_right h)⟩

def memoTaylorWithSlackW43 (r : ℤ) : DyadicBox :=
  ⟨(fusedTaylorLowerW41 r 4).2+fineSlackW38.lo,
   (fusedTaylorUpperW41 r 4).2+fineSlackW38.hi⟩

theorem memoTaylorWithSlack_pos_w43 (r : ℤ) (hr : 0 ≤ r) :
    0 ≤ (memoTaylorWithSlackW43 r).lo ∧
    (memoTaylorWithSlackW43 r).lo ≤ (memoTaylorWithSlackW43 r).hi := by
  constructor
  · change 0 ≤ (fusedTaylorLowerW41 r 4).2+fineSlackW38.lo
    have ha := (fusedTail_pos r hr 4).2
    have hb : -scale ≤ fineSlackW38.lo := by decide +kernel
    omega
  · have hs : fineSlackW38.lo ≤ fineSlackW38.hi := by decide +kernel
    have ht := ordered_of_holds_w41 (holds_taylorPair (holds_point r) 4).2
    rw [← directScalarTaylorBox_eq_w41 r hr] at ht
    change (scalarTaylorLowerW41 r 4).2 ≤ (scalarTaylorUpperW41 r 4).2 at ht
    rw [← fusedTaylorLower_eq_w41,← fusedTaylorUpper_eq_w41] at ht
    exact add_le_add ht hs

def memoExpLowerW43 (n : ℤ) : Option ℤ := do
  let S ← MemoLatticeW41.table (n/fineStepW38)
  let r := n%fineStepW38
  if 0 ≤ S.lo ∧ S.lo ≤ S.hi then
    pure (S.lo*((fusedTaylorLowerW41 r 4).2+fineSlackW38.lo)/scale)
  else pure (S.mul (memoTaylorWithSlackW43 r)).lo

def memoExpUpperW43 (n : ℤ) : Option ℤ := do
  let S ← MemoLatticeW41.table (n/fineStepW38)
  let r := n%fineStepW38
  if 0 ≤ S.lo ∧ S.lo ≤ S.hi then
    pure (ceilQuot (S.hi*((fusedTaylorUpperW41 r 4).2+fineSlackW38.hi)) scale)
  else pure (S.mul (memoTaylorWithSlackW43 r)).hi

theorem memoExpLower_eq_w43 (n : ℤ) :
    memoExpLowerW43 n = (MemoLatticeW41.memoExpPoint n).map DyadicBox.lo := by
  have hn := Int.emod_nonneg n (show fineStepW38 ≠ 0 by norm_num [fineStepW38])
  unfold memoExpLowerW43 MemoLatticeW41.memoExpPoint
  cases h : MemoLatticeW41.table (n/fineStepW38) with
  | none => rfl
  | some S =>
    change (if 0 ≤ S.lo ∧ S.lo ≤ S.hi then
      some (S.lo*((fusedTaylorLowerW41 (n%fineStepW38) 4).2+fineSlackW38.lo)/scale)
      else some (S.mul (memoTaylorWithSlackW43 (n%fineStepW38))).lo) =
      some (S.mul (memoTaylorWithSlackW43 (n%fineStepW38))).lo
    split
    next hs =>
      have t := memoTaylorWithSlack_pos_w43 _ hn
      have m := congrArg DyadicBox.lo (mul_of_nonnegative_w43 S _ hs.1 hs.2 t.1 t.2)
      exact congrArg some m.symm
    next _ => rfl

theorem memoExpUpper_eq_w43 (n : ℤ) :
    memoExpUpperW43 n = (MemoLatticeW41.memoExpPoint n).map DyadicBox.hi := by
  have hn := Int.emod_nonneg n (show fineStepW38 ≠ 0 by norm_num [fineStepW38])
  unfold memoExpUpperW43 MemoLatticeW41.memoExpPoint
  cases h : MemoLatticeW41.table (n/fineStepW38) with
  | none => rfl
  | some S =>
    change (if 0 ≤ S.lo ∧ S.lo ≤ S.hi then
      some (ceilQuot (S.hi*((fusedTaylorUpperW41 (n%fineStepW38) 4).2+fineSlackW38.hi)) scale)
      else some (S.mul (memoTaylorWithSlackW43 (n%fineStepW38))).hi) =
      some (S.mul (memoTaylorWithSlackW43 (n%fineStepW38))).hi
    split
    next hs =>
      have t := memoTaylorWithSlack_pos_w43 _ hn
      have m := congrArg DyadicBox.hi (mul_of_nonnegative_w43 S _ hs.1 hs.2 t.1 t.2)
      exact congrArg some m.symm
    next _ => rfl

def memoExpOneSideW43 (A : DyadicBox) : Option DyadicBox := do
  let l ← memoExpLowerW43 A.lo
  let h ← memoExpUpperW43 A.hi
  pure ⟨l,h⟩

theorem memoExpOneSide_eq_w41 (A : DyadicBox) :
    memoExpOneSideW43 A = MemoLatticeW41.memoExp A := by
  unfold memoExpOneSideW43 MemoLatticeW41.memoExp
  rw [memoExpLower_eq_w43,memoExpUpper_eq_w43]
  cases MemoLatticeW41.memoExpPoint A.lo <;> cases MemoLatticeW41.memoExpPoint A.hi <;> rfl

theorem memoExpOneSide_eq_w38 : memoExpOneSideW43 = fineExpW38 := by
  funext A
  rw [memoExpOneSide_eq_w41,MemoLatticeW41.memoExp_eq_w41]

#print axioms memoExpOneSide_eq_w38
end MathProofs.SequentialRobustLearning
