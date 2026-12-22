import MathProofs.OrderValueBernsteinCheck

namespace OrderValue

def ArrayFrontierCover (b : RationalBernsteinBox) (p : Fin 4 → Array ℤ) : Prop :=
  BernsteinCover frontierAnalytic b.real (fun j => tensorOfArray (p j))

instance : DecidableEq RationalBernsteinBox := fun a b =>
  if h : a.xl=b.xl ∧ a.xu=b.xu ∧ a.yl=b.yl ∧ a.yu=b.yu ∧ a.zl=b.zl ∧ a.zu=b.zu then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; apply h; cases e; simp)

instance (b : RationalBernsteinBox) : Decidable b.inside := by
  unfold RationalBernsteinBox.inside
  infer_instance

theorem array_cover_split (axis : Fin 3) (b : RationalBernsteinBox) (p : Fin 4 → Array ℤ)
    (sl : ArrayFrontierCover (b.split axis false) (fun j => branchArray axis false (p j)))
    (sr : ArrayFrontierCover (b.split axis true) (fun j => branchArray axis true (p j))) :
    ArrayFrontierCover b p := by
  unfold ArrayFrontierCover at *
  fin_cases axis
  · apply cover_split_x
    · simpa [RationalBernsteinBox.split,RationalBernsteinBox.real,
        BernsteinBox.leftX,tensorOfArray_branch,branchTensor] using sl
    · simpa [RationalBernsteinBox.split,RationalBernsteinBox.real,
        BernsteinBox.rightX,tensorOfArray_branch,branchTensor] using sr
  · apply cover_split_y
    · simpa [RationalBernsteinBox.split,RationalBernsteinBox.real,
        BernsteinBox.leftY,tensorOfArray_branch,branchTensor] using sl
    · simpa [RationalBernsteinBox.split,RationalBernsteinBox.real,
        BernsteinBox.rightY,tensorOfArray_branch,branchTensor] using sr
  · apply cover_split_z
    · simpa [RationalBernsteinBox.split,RationalBernsteinBox.real,
        BernsteinBox.leftZ,tensorOfArray_branch,branchTensor] using sl
    · simpa [RationalBernsteinBox.split,RationalBernsteinBox.real,
        BernsteinBox.rightZ,tensorOfArray_branch,branchTensor] using sr

/-- Explicit checked checkpoints keep kernel evaluation at bounded depth.
The proof field on a checkpoint is checked independently of its ancestry. -/
inductive BernsteinTape
  | small (cert : BernsteinCertificate)
  | cut (b : RationalBernsteinBox) (p : Fin 4 → Array ℤ) (h : ArrayFrontierCover b p)
  | split (axis : Fin 3) (left right : BernsteinTape)

def arraysEq (p q : Fin 4 → Array ℤ) : Bool :=
  (List.finRange 4).all (fun j => decide (p j=q j))

theorem arraysEq_sound {p q} (h : arraysEq p q=true) : p=q := by
  funext j
  unfold arraysEq at h
  have w := List.all_eq_true.mp h j (by simp)
  simpa using w

def BernsteinTape.check (b : RationalBernsteinBox) (p : Fin 4 → Array ℤ) :
    BernsteinTape → Bool
  | .small cert => cert.check b p
  | .cut b' p' _ => decide (b=b') && arraysEq p p'
  | .split axis left right =>
    left.check (b.split axis false) (fun j => branchArray axis false (p j)) &&
    right.check (b.split axis true) (fun j => branchArray axis true (p j))

theorem BernsteinTape.sound {cert : BernsteinTape} {b : RationalBernsteinBox}
    {p : Fin 4 → Array ℤ} (hb : b.inside) (h : cert.check b p=true) :
    ArrayFrontierCover b p := by
  induction cert generalizing b p with
  | small cert => exact BernsteinCertificate.sound hb h
  | cut b' p' hc =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    rw [of_decide_eq_true a,arraysEq_sound c]
    exact hc
  | split axis l r L R =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact array_cover_split axis b p (L (b.inside_split axis false hb) hl)
      (R (b.inside_split axis true hb) hr)

#print axioms BernsteinTape.sound
end OrderValue
