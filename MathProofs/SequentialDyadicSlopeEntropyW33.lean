import MathProofs.SequentialDyadicEntropyRuleW33
import MathProofs.SequentialSlopeEntropyDivergenceW33

open Set
namespace MathProofs.SequentialRobustLearning.DyadicBox
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def entropyOddTerminal (B Z : DyadicBox) : Option DyadicBox := do
  let C := (B.squareBox.divInt 2).neg
  let R := B.mul Z
  let E ← expChecked (C.add R)
  let F ← expChecked (C.sub R)
  pure ((E.sub F).divInt 2)

theorem entropyOddTerminal_sound {B Z X : DyadicBox} {b z : ℝ}
    (hB : B.Holds b) (hZ : Z.Holds z) (h : entropyOddTerminal B Z = some X) :
    X.Holds (gapLikelihoodOdd b 1 z) := by
  let C := (B.squareBox.divInt 2).neg
  let R := B.mul Z
  have hc := holds_neg (holds_divInt (holds_squareBox hB) (d := 2) (by decide))
  have hr := holds_mul hB hZ
  change (do
    let E ← expChecked (C.add R)
    let F ← expChecked (C.sub R)
    pure ((E.sub F).divInt 2)) = some X at h
  cases hE : expChecked (C.add R) with
  | none => simp [hE] at h
  | some E =>
    cases hF : expChecked (C.sub R) with
    | none => simp [hE,hF] at h
    | some F =>
      rw [hE,hF] at h
      change some ((E.sub F).divInt 2) = some X at h
      rw [← Option.some.inj h]
      have he := holds_expChecked (holds_add hc hr) hE
      have hf := holds_expChecked (holds_sub hc hr) hF
      have H := holds_divInt (holds_sub he hf) (d := 2) (by decide)
      convert H using 1
      simp only [gapLikelihoodOdd,mul_one,one_pow,Real.sinh_eq,Int.cast_ofNat]
      rw [show -(b^2/2)-b*z = -(b^2/2)+(-(b*z)) by ring,Real.exp_add,Real.exp_add]
      ring

def slopeStableMixBox (W X : DyadicBox) : DyadicBox :=
  (integer 1).add (W.mul (X.sub (integer 1)))

def slopeTerminalAlgebra (B Z W L S DlogL DlogM P : DyadicBox) : DyadicBox :=
  let BA := B.mul ((Z.mul S).sub (B.mul L))
  let H := DlogL.sub DlogM
  let R := ((integer 1).sub W).divPos W
  P.mul ((BA.add ((BA.sub ((integer 2).mul L)).mul H)).add
    (((integer 2).mul R).mul DlogM))

theorem slopeTerminalAlgebra_sound {B Z W X S HL HM P : DyadicBox} {b w z : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1) (hwp : 0 < W.lo)
    (hz : Z.Holds z) (hx : X.Holds (gapLikelihood b 1 z)) (hs : S.Holds (gapLikelihoodOdd b 1 z))
    (hL : HL.Holds (Real.log (gapLikelihood b 1 z)))
    (hM : HM.Holds (Real.log (gapMix w (gapLikelihood b 1 z)))) (hp : P.Holds (phi z)) :
    (slopeTerminalAlgebra B Z W X S HL HM P).Holds (slopeEntropyDensity b w 1 z) := by
  let L := gapLikelihood b 1 z
  let Y := gapLikelihoodOdd b 1 z
  let M := gapMix w L
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hA := holds_mul hb (holds_sub (holds_mul hz hs) (holds_mul hb hx))
  have hR := holds_divPos (holds_sub h1 hw) hw hwp
  have hH := holds_sub hL hM
  have HH := holds_mul hp (holds_add (holds_add hA (holds_mul (holds_sub hA (holds_mul h2 hx)) hH))
    (holds_mul (holds_mul h2 hR) hM))
  convert HH using 1
  simp only [slopeEntropyDensity,slopeCorrEntropy,slopeEntropyLog,slopeLikeA,mul_one,one_mul]
  change phi z*(b*(z*Y-b*L)*(1+(Real.log L-Real.log M))-2*(L*Real.log L-M*Real.log M/w)) =
    phi z*((b*(z*Y-b*L)+(b*(z*Y-b*L)-2*L)*(Real.log L-Real.log M))+
      2*((1-w)/w)*Real.log M)
  field_simp [hw₀.1.ne']
  unfold M gapMix
  ring <;> exact Or.inl trivial

def slopeEntropyTerminalNode (B W Z hintL hintM : DyadicBox) : Option DyadicBox := do
  let L ← entropyLikeTerminal B Z
  let S ← entropyOddTerminal B Z
  let P ← stablePhi Z
  if decide (0 < W.lo) && logHint L hintL && logHint (slopeStableMixBox W L) hintM then
    pure (slopeTerminalAlgebra B Z W L S hintL hintM P)
  else none

theorem slopeEntropyTerminalNode_sound {B W Z hiL hiM Y : DyadicBox} {b w z : ℝ}
    (hB : B.Holds b) (hW : W.Holds w) (hw : w ∈ Ioo 0 1) (hZ : Z.Holds z)
    (h : slopeEntropyTerminalNode B W Z hiL hiM = some Y) :
    Y.Holds (slopeEntropyDensity b w 1 z) := by
  unfold slopeEntropyTerminalNode at h
  cases hX : entropyLikeTerminal B Z with
  | none => simp [hX] at h
  | some X =>
    cases hS : entropyOddTerminal B Z with
    | none => simp [hX,hS] at h
    | some S =>
      cases hP : stablePhi Z with
      | none => simp [hX,hS,hP] at h
      | some P =>
        rw [hX,hS,hP] at h
        change (if decide (0 < W.lo) && logHint X hiL && logHint (slopeStableMixBox W X) hiM then
          some (slopeTerminalAlgebra B Z W X S hiL hiM P) else none) = some Y at h
        split at h
        rename_i hc
        · have hc' := Bool.and_eq_true_iff.mp hc
          have hc'' := Bool.and_eq_true_iff.mp hc'.1
          rw [←Option.some.inj h]
          have hx := entropyLikeTerminal_sound hB hZ hX
          have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
          have hm : (slopeStableMixBox W X).Holds (gapMix w (gapLikelihood b 1 z)) := by
            convert holds_add h1 (holds_mul hW (holds_sub hx h1)) using 1
            unfold gapMix
            ring
          exact slopeTerminalAlgebra_sound hB hW hw (of_decide_eq_true hc''.1) hZ hx
            (entropyOddTerminal_sound hB hZ hS)
            (logHint_sound (gapLikelihood_pos b 1 z) hx hc''.2)
            (logHint_sound (gapMix_pos hw (gapLikelihood_pos b 1 z)) hm hc'.2)
            (stablePhi_sound hZ hP)
        · cases h

#print axioms slopeEntropyTerminalNode_sound
end MathProofs.SequentialRobustLearning.DyadicBox
