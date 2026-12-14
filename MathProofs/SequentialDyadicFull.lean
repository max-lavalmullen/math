import MathProofs.SequentialDyadicQuadrature

/-! Turn any checked rectangle box into a box for the actual infinite-domain
quantity by adding precisely the certified integration and truncation error. -/
namespace MathProofs.SequentialRobustLearning
open Set DyadicBox
set_option maxHeartbeats 800000

noncomputable def appendixFullValue (i : Fin 4) (a b w : ℝ) : ℝ :=
  if hi : i.val < 3 then integratedSaddleJet ⟨i.val,hi⟩ a b w else saddleStateError a b w

def appendixSlackNumerator (i : Fin 4) : ℤ :=
  ![468,36420,4200020,272] i

def appendixSlackBox (i : Fin 4) : DyadicBox :=
  (ratio (-appendixSlackNumerator i) (10^13)).hull (ratio (appendixSlackNumerator i) (10^13))

theorem appendixSlack_exact (i : Fin 4) :
    (14:ℝ)*appendixKernelModulus i/10^13+(2:ℝ)/10^12 = (appendixSlackNumerator i : ℝ)/10^13 := by
  fin_cases i <;> norm_num [Fin.ext_iff,appendixKernelModulus,appendixSlackNumerator,Matrix.cons_val_one,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem appendixFullValue_error (i : Fin 4) {a b w : ℝ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    |appendixFullValue i a b w - appendixRectRule i a b w| ≤ (appendixSlackNumerator i : ℝ)/10^13 := by
  rw [←appendixSlack_exact]
  unfold appendixFullValue
  split
  next hi =>
    have h := appendix_jet_full_error ⟨i.val,hi⟩ ha hb hw
    exact h
  next hi =>
    have hI : i = 3 := Fin.ext (by
      change i.val = (3 : Fin 4).val
      have h := i.isLt
      omega)
    rw [hI]
    exact appendix_state_full_error ha hb hw

theorem appendixFullValueHolds_of_rect (i : Fin 4) {a b w : ℝ} {R : DyadicBox}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (h : R.Holds (appendixRectRule i a b w)) :
    (R.add (appendixSlackBox i)).Holds (appendixFullValue i a b w) := by
  have hE := abs_le.mp (appendixFullValue_error i ha hb hw)
  have hlo := (holds_ratio (-appendixSlackNumerator i) (10^13) (by norm_num : (0:ℤ) < 10^13))
  have hhi := (holds_ratio (appendixSlackNumerator i) (10^13) (by norm_num : (0:ℤ) < 10^13))
  have hD : (appendixSlackBox i).Holds (appendixFullValue i a b w - appendixRectRule i a b w) := by
    refine holds_hull_between hlo hhi ?_ ?_
    · simpa only [Int.cast_neg,neg_div,Int.cast_pow,Int.cast_ofNat] using hE.1
    · norm_num at hE ⊢
      exact hE.2
  have H := holds_add h hD
  rwa [add_sub_cancel] at H

theorem evalRectangle_full_sound (i : Fin 4)
    {A B W R : DyadicBox} {a b w : ℝ}
    (hA : A.Holds a) (hB : B.Holds b) (hW : W.Holds w)
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (he : evalRectangle i A B W = some R) :
    (R.add (appendixSlackBox i)).Holds (appendixFullValue i a b w) :=
  appendixFullValueHolds_of_rect i ha hb hw (evalRectangle_sound i hA hB hW he)

#print axioms appendixFullValue_error
#print axioms evalRectangle_full_sound
end MathProofs.SequentialRobustLearning
