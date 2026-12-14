import MathProofs.SequentialFixedStateCurvatureShiftW39
import MathProofs.SequentialDyadicShiftRiskCoreW38

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1500000

def dyadicFixedStateWeightW39 (eval : DyadicBox → Option DyadicBox)
    (B W U Y : DyadicBox) : Option DyadicBox := do
  let X := (B.mul U).mul Y
  let P ← eval X
  let N ← eval X.neg
  let E ← eval (((B.mul U).squareBox).divInt 2)
  if W.lo ≤ 0 then none else
    let K := (((integer 2).mul ((integer 1).sub W)).divPos W).mul E
    let V := P.add N
    let D := V.add K
    let D3 := D.squareBox.mul D
    if D3.lo ≤ 0 then none else
      let numer := (((B.mul (U.squareBox.mul U)).mul (((integer 2).mul N).add K)).mul
        ((integer 4).add (K.mul V)))
      some (numer.divPos D3)

theorem dyadicFixedStateWeight_sound_w39 {eval : DyadicBox → Option DyadicBox}
    (he : ExpSound eval) {B W U Y F : DyadicBox} {b w u y : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hy : Y.Holds y)
    (hw0 : w ∈ Ioo 0 1) (h : dyadicFixedStateWeightW39 eval B W U Y = some F) :
    F.Holds (fixedStateWeight b w u y) := by
  let X := (B.mul U).mul Y
  let T := ((B.mul U).squareBox).divInt 2
  have hX : X.Holds (b*u*y) := holds_mul (holds_mul hb hu) hy
  have hT : T.Holds (b^2*u^2/2) := by
    convert holds_divInt (holds_squareBox (holds_mul hb hu)) (show (0:ℤ) < 2 by decide) using 1
    push_cast
    ring
  unfold dyadicFixedStateWeightW39 at h
  cases hp : eval X with
  | none => simp [X,hp] at h
  | some P =>
    cases hn : eval X.neg with
    | none => simp [X,hp,hn] at h
    | some N =>
      cases he' : eval T with
      | none => simp [X,T,hp,hn,he'] at h
      | some E =>
        have hp' : eval ((B.mul U).mul Y) = some P := hp
        have hn' : eval ((B.mul U).mul Y).neg = some N := hn
        have he'' : eval (((B.mul U).squareBox).divInt 2) = some E := he'
        simp only [hp',hn',he'',Option.bind_some] at h
        split at h
        · contradiction
        rename_i hWL
        let K := (((integer 2).mul ((integer 1).sub W)).divPos W).mul E
        let V := P.add N
        let D := V.add K
        let D3 := D.squareBox.mul D
        have hPP := he hX hp
        have hNN := he (holds_neg hX) hn
        have hEE := he hT he'
        have hWP : 0 < W.lo := lt_of_not_ge hWL
        have hK : K.Holds (2*((1-w)/w)*Real.exp (b^2*u^2/2)) := by
          have H := holds_mul (holds_divPos
            (holds_mul (holds_integer 2) (holds_sub (holds_integer 1) hw)) hw hWP) hEE
          convert H using 1 <;> push_cast <;> ring
        have hV := holds_add hPP hNN
        have hD := holds_add hV hK
        have hD3 := holds_mul (holds_squareBox hD) hD
        change (if D3.lo ≤ 0 then none else some _) = some F at h
        split at h
        · contradiction
        rename_i hDL
        rw [←Option.some.inj h]
        have hNum := holds_mul
          (holds_mul (holds_mul hb (holds_mul (holds_squareBox hu) hu))
            (holds_add (holds_mul (holds_integer 2) hNN) hK))
          (holds_add (holds_integer 4) (holds_mul hK hV))
        have hQ := holds_divPos hNum hD3 (lt_of_not_ge hDL)
        have hE := fixedStateWeight_exp (b:=b) (w:=w) (u:=u) (z:=y) hw0
        rw [←hE]
        convert hQ using 1 <;> push_cast <;> ring

def dyadicShiftedFixedFirstW39 (eval : DyadicBox → Option DyadicBox)
    (A B W U Z : DyadicBox) : Option DyadicBox := do
  let T := A.mul U
  let P ← dyadicFixedStateWeightW39 eval B W U (Z.add T)
  let N ← dyadicFixedStateWeightW39 eval B W U (Z.neg.add T)
  let G ← fastPhi eval Z
  some (((U.mul Z).mul G).mul (P.sub N))

theorem dyadicShiftedFixedFirst_sound_w39 {eval : DyadicBox → Option DyadicBox}
    (he : ExpSound eval) {A B W U Z F : DyadicBox} {a b w u z : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (hw0 : w ∈ Ioo 0 1) (h : dyadicShiftedFixedFirstW39 eval A B W U Z = some F) :
    F.Holds (shiftedFixedStateFirstW39 a b w u z) := by
  unfold dyadicShiftedFixedFirstW39 at h
  dsimp only at h
  cases hp : dyadicFixedStateWeightW39 eval B W U (Z.add (A.mul U)) with
  | none => simp [hp] at h
  | some P =>
    cases hn : dyadicFixedStateWeightW39 eval B W U (Z.neg.add (A.mul U)) with
    | none => simp [hp,hn] at h
    | some N =>
      cases hg : fastPhi eval Z with
      | none => simp [hp,hn,hg] at h
      | some G =>
        simp only [hp,hn,hg] at h
        rw [←Option.some.inj h]
        exact holds_mul (holds_mul (holds_mul hu hz) (fastPhi_sound he hz hg))
          (holds_sub (dyadicFixedStateWeight_sound_w39 he hb hw hu (holds_add hz (holds_mul ha hu)) hw0 hp)
            (dyadicFixedStateWeight_sound_w39 he hb hw hu (holds_add (holds_neg hz) (holds_mul ha hu)) hw0 hn))

#print axioms dyadicShiftedFixedFirst_sound_w39
end MathProofs.SequentialRobustLearning
