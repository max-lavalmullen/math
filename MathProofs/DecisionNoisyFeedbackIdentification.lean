import MathProofs.DecisionNoisyFeedbackFiniteCompare
import MathProofs.DecisionNoisyFeedbackLimit
namespace DecisionNoisyFeedback
noncomputable section

theorem ordered_three_score (a b:ℝ) (A':a≤1) (H:1≤a+b) (O:b≤a) :
    maxGeneralScore a b 3=1+a+b := by
  have L:=maxGeneralScore_bound a b 3 2 (by decide)
  have E₂:generalBalancedScore a b 3 2=1+a+b:=by
    unfold generalBalancedScore generalScore mixedDist
    rw [if_pos O,max_eq_left O]
    norm_num
  apply le_antisymm
  · unfold maxGeneralScore
    let t:Fin 4:=generalOptimalTotal a b 3
    change generalBalancedScore a b 3 t.val≤1+a+b
    have E:t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3:=by omega
    rcases E with E|E|E|E <;> rw [E]
    · unfold generalBalancedScore generalScore mixedDist
      rw [if_pos O,max_eq_left O]
      norm_num
      linarith
    · unfold generalBalancedScore generalScore mixedDist
      rw [if_pos O,max_eq_left O]
      norm_num
      linarith
    · rw [E₂]
    · unfold generalBalancedScore generalScore mixedDist
      rw [if_pos O,max_eq_left O]
      norm_num
      linarith
  · rw [E₂] at L
    exact L

theorem three_score (a b:ℝ) (A':a≤1) (B':b≤1) (H:1≤a+b) :
    maxGeneralScore a b 3=1+a+b := by
  rcases le_total b a with O|O
  · exact ordered_three_score a b A' H O
  · rw [maxGeneralScore_sym]
    convert ordered_three_score b a B' (by linarith) O using 1 <;> ring

theorem three_value (a b:ℝ) (A':a≤1) (B':b≤1) (H:1≤a+b) :
    generalValue a b 3=(4+a+b)/6 := by
  unfold generalValue
  rw [three_score a b A' B' H]
  norm_num
  ring

theorem value_identification (a b c d:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (C:0≤c) (C':c≤1) (D:0≤d) (D':d≤1) (H:1<a+b) (H':1<c+d)
    (F:generalValue a b 3=generalValue c d 3) (G:continuousScore a b=continuousScore c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rw [three_value a b A' B' H.le,three_value c d C' D' H'.le] at F
  have S:a+b=c+d:=by linarith
  have P:0 < min a b:=lt_min (by linarith) (by linarith)
  have Q:0 < min c d:=lt_min (by linarith) (by linarith)
  have R:0<a+b-1:=by linarith
  unfold continuousScore at G
  rw [←S] at G
  have J:(a+b-1)^2/(8*min a b)=(a+b-1)^2/(8*min c d):=by linarith
  have E:= (div_eq_div_iff (by positivity:8*min a b≠0) (by positivity:8*min c d≠0)).mp J
  have M:min a b=min c d:=by
    have E' : (a+b-1)^2*(8*min c d-8*min a b)=0:=by linarith
    rcases mul_eq_zero.mp E' with E'|E'
    · exact False.elim ((pow_ne_zero 2 R.ne') E')
    · linarith
  rcases le_total a b with O|O <;> rcases le_total c d with T|T
  · rw [min_eq_left O,min_eq_left T] at M
    exact Or.inl ⟨M,by linarith⟩
  · rw [min_eq_left O,min_eq_right T] at M
    exact Or.inr ⟨M,by linarith⟩
  · rw [min_eq_right O,min_eq_left T] at M
    exact Or.inr ⟨by linarith,M⟩
  · rw [min_eq_right O,min_eq_right T] at M
    exact Or.inl ⟨by linarith,M⟩

#print axioms three_score
#print axioms three_value
#print axioms value_identification
end
end DecisionNoisyFeedback
