import MathProofs.SequentialDyadicSlopeEntropyW33
import MathProofs.SequentialEntropyWeightTransferW34

open Set
namespace MathProofs.SequentialRobustLearning.DyadicBox
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

def entropyWeightNode (B W Z : DyadicBox) : Option DyadicBox := do
  let L ← entropyLikeTerminal B Z
  let P ← stablePhi Z
  let M := slopeStableMixBox W L
  if 0 < M.lo then
    pure ((P.mul ((L.sub (integer 1)).squareBox)).divPos M)
  else none

theorem entropyWeightNode_sound {B W Z X : DyadicBox} {b w z : ℝ}
    (hB : B.Holds b) (hW : W.Holds w) (hZ : Z.Holds z)
    (h : entropyWeightNode B W Z = some X) : X.Holds (entropyWeightDensity b w z) := by
  unfold entropyWeightNode at h
  cases hL : entropyLikeTerminal B Z with
  | none => simp [hL] at h
  | some L =>
    cases hP : stablePhi Z with
    | none => simp [hL,hP] at h
    | some P =>
      rw [hL,hP] at h
      change (if 0 < (slopeStableMixBox W L).lo then
        some ((P.mul ((L.sub (integer 1)).squareBox)).divPos (slopeStableMixBox W L))
        else none) = some X at h
      split at h
      next hm =>
        rw [←Option.some.inj h]
        have hLc := entropyLikeTerminal_sound hB hZ hL
        have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
        have hM : (slopeStableMixBox W L).Holds (gapMix w (gapLikelihood b 1 z)) := by
          convert holds_add h1 (holds_mul hW (holds_sub hLc h1)) using 1
          unfold gapMix
          ring
        exact holds_divPos (holds_mul (stablePhi_sound hZ hP)
          (holds_squareBox (holds_sub hLc h1))) hM hm
      next => cases h

#print axioms entropyWeightNode_sound
end MathProofs.SequentialRobustLearning.DyadicBox
