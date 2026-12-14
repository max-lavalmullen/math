import MathProofs.SequentialPowerLatticeW37
import MathProofs.SequentialDyadicLattice256Literal
import MathProofs.SequentialDyadicSignedForecast

/-! A precise exponential evaluator for the tight Appendix margins.
A 1/256 lattice anchor handles the large phase; a degree-four Taylor
enclosure handles an exact Euclidean residual in [0,1/256). -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1200000

def fineStepW38 : ℤ := 2^120

def fineSlackW38 : DyadicBox :=
  (ratio (-1) (10^14)).hull (ratio 1 (10^14))

def fineExpPointW38 (n : ℤ) : Option DyadicBox := do
  let S ← latticeEvalFastW37 (n/fineStepW38)
  let T := (taylorPair (point (n%fineStepW38)) 4).2
  pure (S.mul (T.add fineSlackW38))

def fineExpW38 (A : DyadicBox) : Option DyadicBox := do
  let L ← fineExpPointW38 A.lo
  let R ← fineExpPointW38 A.hi
  pure ⟨L.lo,R.hi⟩

theorem fine_exp_point_sound_w38 {n : ℤ} {D : DyadicBox}
    (h : fineExpPointW38 n = some D) : D.Holds (Real.exp ((n:ℝ)/(scale:ℝ))) := by
  let k := n/fineStepW38
  let j := n%fineStepW38
  let y : ℝ := (j:ℝ)/(scale:ℝ)
  have hj : 0 ≤ j := Int.emod_nonneg _ (by norm_num [fineStepW38])
  have hjH : j < fineStepW38 := Int.emod_lt_of_pos _ (by norm_num [fineStepW38])
  have jy : 0 ≤ y := div_nonneg (by exact_mod_cast hj) scaleR_pos.le
  have jY : |y| ≤ 1/256 := by
    rw [abs_of_nonneg jy]
    dsimp only [y]
    rw [div_le_iff₀ scaleR_pos]
    have H : (j:ℝ) ≤ (fineStepW38:ℝ) := by exact_mod_cast hjH.le
    exact H.trans_eq (by norm_num [fineStepW38,scale])
  have hsplit : (n:ℝ)/(scale:ℝ) = (k:ℝ)/256+y := by
    have E : (j:ℝ)+(fineStepW38:ℝ)*(k:ℝ) = (n:ℝ) := by
      exact_mod_cast Int.emod_add_ediv n fineStepW38
    rw [←E,add_div]
    dsimp only [y]
    have hE : (fineStepW38:ℝ)/(scale:ℝ) = 1/256 := by norm_num [fineStepW38,scale]
    calc
      _ = (j:ℝ)/(scale:ℝ)+(fineStepW38:ℝ)/(scale:ℝ)*(k:ℝ) := by ring
      _ = _ := by rw [hE]; ring
  let P := ∑ m ∈ Finset.range 5, y^m/(m.factorial:ℝ)
  have hE : |Real.exp y-P| ≤ 1/10^14 := by
    have X := Real.exp_bound (jY.trans (by norm_num)) (n:=5) (by decide)
    refine X.trans ?_
    have Y := pow_le_pow_left₀ (abs_nonneg y) jY 5
    norm_num at Y ⊢
    linarith only [Y]
  have e := abs_le.mp hE
  have hSl : fineSlackW38.Holds (Real.exp y-P) := by
    refine holds_hull_between (holds_ratio (-1) (10^14) (by norm_num))
      (holds_ratio 1 (10^14) (by norm_num)) ?_ ?_
    · norm_num
      linarith only [e.1]
    · norm_num
      linarith only [e.2]
  have hT := holds_add (holds_taylorPair (holds_point j) 4).2 hSl
  change ((taylorPair (point j) 4).2.add fineSlackW38).Holds (P+(Real.exp y-P)) at hT
  rw [add_sub_cancel] at hT
  unfold fineExpPointW38 at h
  change (latticeEvalFastW37 k >>= fun S ↦ some (S.mul ((taylorPair (point j) 4).2.add fineSlackW38))) = some D at h
  cases hx : latticeEvalFastW37 k with
  | none => simp [hx] at h
  | some S =>
    simp only [hx,Option.bind_some] at h
    rw [←Option.some.inj h,hsplit,Real.exp_add]
    rw [latticeEvalFastW37_eq] at hx
    exact holds_mul (ExpLattice256.eval_sound lattice256Literal_valid hx) hT

theorem fineExp_sound_w38 : ExpSound fineExpW38 := by
  intro A R x hx hR
  unfold fineExpW38 at hR
  cases hL : fineExpPointW38 A.lo with
  | none => simp [hL] at hR
  | some L =>
    cases hH : fineExpPointW38 A.hi with
    | none => simp [hL,hH] at hR
    | some H =>
      simp only [hL,hH,Option.bind_some] at hR
      rw [←Option.some.inj hR]
      exact ⟨(fine_exp_point_sound_w38 hL).1.trans (Real.exp_le_exp.mpr hx.1),
        (Real.exp_le_exp.mpr hx.2).trans (fine_exp_point_sound_w38 hH).2⟩

#print axioms fineExp_sound_w38
end MathProofs.SequentialRobustLearning
