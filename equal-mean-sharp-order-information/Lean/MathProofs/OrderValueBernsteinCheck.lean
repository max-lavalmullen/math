import MathProofs.OrderValueBernsteinArray
import MathProofs.OrderValueEqualMeansTransfer

namespace OrderValue
set_option maxHeartbeats 300000
set_option profiler true

structure RationalBernsteinBox where
  xl : ℚ
  xu : ℚ
  yl : ℚ
  yu : ℚ
  zl : ℚ
  zu : ℚ

def RationalBernsteinBox.real (b : RationalBernsteinBox) : BernsteinBox :=
  ⟨b.xl,b.xu,b.yl,b.yu,b.zl,b.zu⟩

def RationalBernsteinBox.split (b : RationalBernsteinBox) (axis : Fin 3) (right : Bool) :=
  if axis=0 then
    if right then {b with xl := (b.xl+b.xu)/2} else {b with xu := (b.xl+b.xu)/2}
  else if axis=1 then
    if right then {b with yl := (b.yl+b.yu)/2} else {b with yu := (b.yl+b.yu)/2}
  else
    if right then {b with zl := (b.zl+b.zu)/2} else {b with zu := (b.zl+b.zu)/2}

def RationalBernsteinBox.inside (b : RationalBernsteinBox) : Prop :=
  (0≤b.xl ∧ b.xl≤b.xu ∧ b.xu≤1) ∧
  (0≤b.yl ∧ b.yl≤b.yu ∧ b.yu≤1) ∧
  (0≤b.zl ∧ b.zl≤b.zu ∧ b.zu≤1)

theorem RationalBernsteinBox.inside_split (b : RationalBernsteinBox)
    (axis : Fin 3) (r : Bool) (h : b.inside) : (b.split axis r).inside := by
  rcases h with ⟨⟨a,b0,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩
  fin_cases axis <;> cases r <;> simp [RationalBernsteinBox.split,RationalBernsteinBox.inside] <;>
    (repeat' apply And.intro) <;> linarith

private def gb (x y : ℚ) := x+(1-x)*y
private def gc (x y z : ℚ) := gb x y+(1-gb x y)*z
def RationalBernsteinBox.near (b : RationalBernsteinBox) : Bool :=
  decide (b.xu≤1/100 ∧ 27/100≤gb b.xl b.yl ∧ gb b.xu b.yu≤57/200 ∧
    94/125≤gc b.xl b.yl b.zl ∧ gc b.xu b.yu b.zu≤781/1000)

private lemma between_real {l u v : ℝ} (lu : l≤u) (v0 : 0≤v) (v1 : v≤1) :
    l≤l+(u-l)*v ∧ l+(u-l)*v≤u := by
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr lu) v0]
  · linarith [mul_le_mul_of_nonneg_left v1 (sub_nonneg.mpr lu)]

private lemma b_mono {x y u v : ℝ} (x0 : 0≤x) (u1 : u≤1) (y0 : 0≤y) (v1 : v≤1)
    (h : x≤u) (k : y≤v) : eqMidB x y≤eqMidB u v := by
  have Z := mul_le_mul (show 1-u≤1-x by linarith) (show 1-v≤1-y by linarith)
    (show 0≤1-v by linarith) (show 0≤1-x by linarith)
  unfold eqMidB
  nlinarith

private lemma b_mem {x y : ℝ} (x0 : 0≤x) (x1 : x≤1) (y0 : 0≤y) (y1 : y≤1) :
    0≤eqMidB x y ∧ eqMidB x y≤1 :=
  ⟨x0.trans (between_real x1 y0 y1).1,(between_real x1 y0 y1).2⟩

theorem RationalBernsteinBox.near_sound (b : RationalBernsteinBox) (hb : b.inside)
    (hn : b.near=true) {p} : BernsteinCover frontierAnalytic b.real p := by
  apply cover_analytic
  intro x y z x0 x1 y0 y1 z0 z1
  rcases hb with ⟨⟨xl0,xlu,xu1⟩,⟨yl0,ylu,yu1⟩,⟨zl0,zlu,zu1⟩⟩
  obtain ⟨a,b1,c,d,e⟩ := of_decide_eq_true hn
  let X : ℝ := b.xl+(b.xu-b.xl)*x
  let Y : ℝ := b.yl+(b.yu-b.yl)*y
  let Z : ℝ := b.zl+(b.zu-b.zl)*z
  have BX : (b.xl:ℝ)≤X ∧ X≤b.xu := between_real (by exact_mod_cast xlu) x0 x1
  have BY : (b.yl:ℝ)≤Y ∧ Y≤b.yu := between_real (by exact_mod_cast ylu) y0 y1
  have BZ : (b.zl:ℝ)≤Z ∧ Z≤b.zu := between_real (by exact_mod_cast zlu) z0 z1
  have X0 : 0≤X := (show 0≤(b.xl:ℝ) by exact_mod_cast xl0).trans BX.1
  have Y0 : 0≤Y := (show 0≤(b.yl:ℝ) by exact_mod_cast yl0).trans BY.1
  have X1 : X≤1 := BX.2.trans (by exact_mod_cast xu1)
  have Y1 : Y≤1 := BY.2.trans (by exact_mod_cast yu1)
  have BL : eqMidB (b.xl:ℝ) b.yl≤eqMidB X Y :=
    b_mono (by exact_mod_cast xl0) X1 (by exact_mod_cast yl0) Y1 BX.1 BY.1
  have BU : eqMidB X Y≤eqMidB (b.xu:ℝ) b.yu :=
    b_mono X0 (by exact_mod_cast xu1) Y0 (by exact_mod_cast yu1) BX.2 BY.2
  have CL : eqMidC (b.xl:ℝ) b.yl b.zl≤eqMidC X Y Z :=
    b_mono (b_mem (by exact_mod_cast xl0) (le_trans BX.1 X1)
      (by exact_mod_cast yl0) (le_trans BY.1 Y1)).1 (b_mem X0 X1 Y0 Y1).2
      (by exact_mod_cast zl0) (BZ.2.trans (by exact_mod_cast zu1)) BL BZ.1
  have CU : eqMidC X Y Z≤eqMidC (b.xu:ℝ) b.yu b.zu :=
    b_mono (b_mem X0 X1 Y0 Y1).1
      (b_mem (X0.trans BX.2) (by exact_mod_cast xu1) (Y0.trans BY.2) (by exact_mod_cast yu1)).2
      ((show 0≤(b.zl:ℝ) by exact_mod_cast zl0).trans BZ.1) (by exact_mod_cast zu1) BU BZ.2
  change equalFrontierBox X (eqMidB X Y) (eqMidC X Y Z)
  have aa := (Rat.cast_le (K:=ℝ)).2 a
  have bB := (Rat.cast_le (K:=ℝ)).2 b1
  have cC := (Rat.cast_le (K:=ℝ)).2 c
  have dD := (Rat.cast_le (K:=ℝ)).2 d
  have eE := (Rat.cast_le (K:=ℝ)).2 e
  simp only [gb,gc,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] at aa bB cC dD eE
  exact ⟨BX.2.trans aa, bB.trans BL, BU.trans cC, dD.trans CL, CU.trans eE⟩

inductive BernsteinCertificate where
  | near
  | leaf (j : Fin 4)
  | split (axis : Fin 3) (left right : BernsteinCertificate)

def BernsteinCertificate.check (box : RationalBernsteinBox)
    (p : Fin 4 → Array ℤ) : BernsteinCertificate → Bool
  | .near => box.near
  | .leaf j => cubeNonnegative (p j)
  | .split axis left right =>
    left.check (box.split axis false) (fun j => branchArray axis false (p j)) &&
    right.check (box.split axis true) (fun j => branchArray axis true (p j))

theorem BernsteinCertificate.sound {cert : BernsteinCertificate}
    {b : RationalBernsteinBox} {p : Fin 4 → Array ℤ} (hb : b.inside)
    (h : cert.check b p=true) :
    BernsteinCover frontierAnalytic b.real (fun j => tensorOfArray (p j)) := by
  induction cert generalizing b p with
  | near => exact b.near_sound hb h
  | leaf j => exact cover_tensor j (tensorOfArray_nonneg (p j) h)
  | split axis l r L R =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    have sl := L (b.inside_split axis false hb) hl
    have sr := R (b.inside_split axis true hb) hr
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

#print axioms BernsteinCertificate.sound
end OrderValue
