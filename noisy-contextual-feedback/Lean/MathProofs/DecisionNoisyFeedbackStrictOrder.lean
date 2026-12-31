import MathProofs.DecisionNoisyFeedbackAllBinary
import MathProofs.DecisionNoisyFeedbackGarbling
namespace DecisionNoisyFeedback
open Finset
noncomputable section

theorem binary_feedback_row_difference (Q G:Fin 2→Fin 2→ℝ)
    (S:∀ b,∑ y,Q b y=1) :
    garbleFeedback Q G 0 0-garbleFeedback Q G 1 0=
      (Q 0 0-Q 1 0)*(G 0 0-G 1 0) := by
  have S0:=S 0
  have S1:=S 1
  rw [Fin.sum_univ_two] at S0 S1
  unfold garbleFeedback
  rw [Fin.sum_univ_two,Fin.sum_univ_two,
    show Q 0 1=1-Q 0 0 by linarith,
    show Q 1 1=1-Q 1 0 by linarith]
  ring

theorem equal_binary_difference_garbling (Q G:Fin 2→Fin 2→ℝ)
    (S:∀ b,∑ y,Q b y=1) (GN:∀ b y,0≤G b y) (GS:∀ b,∑ y,G b y=1)
    (D:Q 0 0≠Q 1 0)
    (E: |garbleFeedback Q G 0 0-garbleFeedback Q G 1 0|=|Q 0 0-Q 1 0|) :
    G 0 0=1 ∧ G 1 0=0 ∨ G 0 0=0 ∧ G 1 0=1 := by
  rw [binary_feedback_row_difference Q G S,abs_mul] at E
  have P:0 < |Q 0 0-Q 1 0|:=abs_pos.mpr (sub_ne_zero.mpr D)
  have J:|G 0 0-G 1 0| = 1:=by
    apply (mul_left_cancel₀ P.ne')
    simpa using E
  have M:=binaryRow_le_one G GN GS
  rcases le_total (G 1 0) (G 0 0) with H|H
  · rw [abs_of_nonneg (sub_nonneg.mpr H)] at J
    exact Or.inl ⟨by linarith [GN 1 0,M 0 0],by linarith [GN 1 0,M 0 0]⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr H)] at J
    exact Or.inr ⟨by linarith [GN 0 0,M 1 0],by linarith [GN 0 0,M 1 0]⟩

theorem sameTV_non_garbling (d:ℝ) (D:0<d) (D':d<1) (G:Fin 2→Fin 2→ℝ)
    (GN:∀ b y,0≤G b y) (GS:∀ b,∑ y,G b y=1) :
    garbleFeedback (binaryChannel 1 d) G≠binaryChannel ((1+d)/2) ((1+d)/2) := by
  intro E
  let Q:=binaryChannel 1 d
  have S:=channel_sum 1 d
  have N:Q 0 0≠Q 1 0:=by simp [Q,binaryChannel];linarith
  have F : |garbleFeedback Q G 0 0-garbleFeedback Q G 1 0|=|Q 0 0-Q 1 0| := by
    change _ = |binaryChannel 1 d 0 0-binaryChannel 1 d 1 0|
    change |garbleFeedback (binaryChannel 1 d) G 0 0-garbleFeedback (binaryChannel 1 d) G 1 0|=_
    rw [E]
    simp [binaryChannel]
    congr 1
    ring
  have R:=equal_binary_difference_garbling Q G S GN GS N F
  have H0:=congrFun (congrFun E 0) 0
  unfold garbleFeedback at H0
  rw [Fin.sum_univ_two] at H0
  simp [binaryChannel] at H0
  rcases R with ⟨G0,G1⟩|⟨G0,G1⟩ <;> linarith

theorem sameTV_non_garbling_reverse (d:ℝ) (D:0<d) (D':d<1) (G:Fin 2→Fin 2→ℝ)
    (GN:∀ b y,0≤G b y) (GS:∀ b,∑ y,G b y=1) :
    garbleFeedback (binaryChannel ((1+d)/2) ((1+d)/2)) G≠binaryChannel 1 d := by
  intro E
  let Q:=binaryChannel ((1+d)/2) ((1+d)/2)
  have S:=channel_sum ((1+d)/2) ((1+d)/2)
  have N:Q 0 0≠Q 1 0:=by simp [Q,binaryChannel];linarith
  have F : |garbleFeedback Q G 0 0-garbleFeedback Q G 1 0|=|Q 0 0-Q 1 0| := by
    change |garbleFeedback (binaryChannel ((1+d)/2) ((1+d)/2)) G 0 0-
      garbleFeedback (binaryChannel ((1+d)/2) ((1+d)/2)) G 1 0|=_
    rw [E]
    simp [Q,binaryChannel]
    congr 1
    ring
  have R:=equal_binary_difference_garbling Q G S GN GS N F
  have H0:=congrFun (congrFun E 0) 0
  unfold garbleFeedback at H0
  rw [Fin.sum_univ_two] at H0
  simp [binaryChannel] at H0
  rcases R with ⟨G0,G1⟩|⟨G0,G1⟩ <;> rw [G0,G1] at H0 <;> linarith

#print axioms binary_feedback_row_difference
#print axioms equal_binary_difference_garbling
#print axioms sameTV_non_garbling
#print axioms sameTV_non_garbling_reverse
end
end DecisionNoisyFeedback
