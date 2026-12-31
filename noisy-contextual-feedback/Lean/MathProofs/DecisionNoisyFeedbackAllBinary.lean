import MathProofs.DecisionNoisyFeedbackGeneralExact
import MathProofs.DecisionNoisyFeedbackRelabel
namespace DecisionNoisyFeedback
open Finset
open DecisionFeedback (Incidence)
noncomputable section
variable {X:Type} [Fintype X] [DecidableEq X] [Nonempty X]

def orientedA (Q:Fin 2→Fin 2→ℝ) : ℝ := max (Q 0 0) (Q 1 0)
def orientedB (Q:Fin 2→Fin 2→ℝ) : ℝ := max (Q 0 1) (Q 1 1)

theorem binaryRow_le_one (Q:Fin 2→Fin 2→ℝ) (N:∀ b y,0≤Q b y) (S:∀ b,∑ y,Q b y=1) :
    ∀ b y,Q b y≤1 := by
  intro b y
  have h:=S b
  rw [Fin.sum_univ_two] at h
  have E:y=0 ∨ y=1:=by omega
  rcases E with rfl|rfl <;> linarith [N b 0,N b 1]

theorem binary_orientation (Q:Fin 2→Fin 2→ℝ) (N:∀ b y,0≤Q b y) (S:∀ b,∑ y,Q b y=1) :
    0≤orientedA Q ∧ orientedA Q≤1 ∧ 0≤orientedB Q ∧ orientedB Q≤1 ∧
    1≤orientedA Q+orientedB Q ∧
    ∃ σ:Equiv.Perm (Fin 2), relabelRows Q σ=binaryChannel (orientedA Q) (orientedB Q) := by
  have Q1:=binaryRow_le_one Q N S
  have S0:=S 0
  have S1:=S 1
  rw [Fin.sum_univ_two] at S0 S1
  have hA:0≤orientedA Q:=le_trans (N 0 0) (le_max_left _ _)
  have hB:0≤orientedB Q:=le_trans (N 0 1) (le_max_left _ _)
  have A1:orientedA Q≤1:=max_le (Q1 0 0) (Q1 1 0)
  have B1:orientedB Q≤1:=max_le (Q1 0 1) (Q1 1 1)
  have H:1≤orientedA Q+orientedB Q:=by
    have C:=le_max_left (Q 0 0) (Q 1 0)
    have D:=le_max_left (Q 0 1) (Q 1 1)
    unfold orientedA orientedB
    linarith
  refine ⟨hA,A1,hB,B1,H,?_⟩
  rcases le_total (Q 1 0) (Q 0 0) with O|O
  · refine ⟨Equiv.refl _,?_⟩
    have R:Q 0 1≤Q 1 1:=by linarith
    unfold orientedA orientedB
    rw [max_eq_left O,max_eq_right R]
    ext b y
    fin_cases b <;> fin_cases y <;> simp [relabelRows,binaryChannel] <;> linarith
  · refine ⟨Equiv.swap 0 1,?_⟩
    have R:Q 1 1≤Q 0 1:=by linarith
    unfold orientedA orientedB
    rw [max_eq_right O,max_eq_left R]
    ext b y
    fin_cases b <;> fin_cases y <;>
      norm_num [relabelRows,binaryChannel,Equiv.swap_apply_left,Equiv.swap_apply_right] <;> linarith

theorem arbitrary_binary_value (Q:Fin 2→Fin 2→ℝ) (N:∀ b y,0≤Q b y) (S:∀ b,∑ y,Q b y=1) :
    bestValue (X:=X) (M:=Fin 2) Q 2=generalValue (orientedA Q) (orientedB Q) (Fintype.card X) := by
  obtain ⟨A,A',B,B',H,σ,E⟩:=binary_orientation Q N S
  rw [←relabel_value (X:=X) (M:=Fin 2) Q N σ 2 (by omega),E]
  exact general_bestValue (orientedA Q) (orientedB Q) A A' B B' H

theorem arbitrary_binary_upper {S:Type} [Fintype S] (Q:Fin 2→Fin 2→ℝ) (N:∀ b y,0≤Q b y) (QS:∀ b,∑ y,Q b y=1)
    (p:S→StochasticProtocol X (Fin 2) (Fin 2) (Fin 2)) (w:S→ℝ)
    (WN:∀ s,0≤w s) (WS:∑ s,w s=1) (I:Nonempty (Incidence X 2)) (R:ℝ)
    (G:∀ i:Incidence X 2,R≤∑ s,w s*stochPay Q (p s) i.val.1 i.val.2) :
    R≤generalValue (orientedA Q) (orientedB Q) (Fintype.card X) := by
  rw [←arbitrary_binary_value (X:=X) Q N QS]
  exact shared_upper Q N p w WN WS 2 (by omega) I R G

theorem arbitrary_binary_attained (Q:Fin 2→Fin 2→ℝ) (N:∀ b y,0≤Q b y) (QS:∀ b,∑ y,Q b y=1) :
    ∃ p:Equiv.Perm X→StochasticProtocol X (Fin 2) (Fin 2) (Fin 2),
      ∀ i:Incidence X 2,
        (∑ σ,stochPay Q (p σ) i.val.1 i.val.2)/(Fintype.card (Equiv.Perm X):ℝ)=
          generalValue (orientedA Q) (orientedB Q) (Fintype.card X) := by
  rw [←arbitrary_binary_value (X:=X) Q N QS]
  exact stochastic_attained Q 2

#print axioms binary_orientation
#print axioms arbitrary_binary_value
#print axioms arbitrary_binary_upper
#print axioms arbitrary_binary_attained
end
end DecisionNoisyFeedback
