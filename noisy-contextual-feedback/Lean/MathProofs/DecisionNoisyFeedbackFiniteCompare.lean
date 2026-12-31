import MathProofs.DecisionNoisyFeedbackGeneralExact
namespace DecisionNoisyFeedback
noncomputable section

theorem ordered_score_spread (a b c d u v w z:ℝ)
    (O:b≤a) (O':d≤c) (E:a+b=c+d) (L:a≤c)
    (U:v≤u) (W:z≤w) (WN:0≤w) (ZN:0≤z) :
    generalScore a b u v w z≤generalScore c d u v w z := by
  have P:0≤2*w*z+(u-v)*(w-z):=add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr U) (sub_nonneg.mpr W))
  have R:generalScore c d u v w z-generalScore a b u v w z=
       (c-a)*(2*w*z+(u-v)*(w-z)) := by
    unfold generalScore mixedDist
    rw [max_eq_left O,max_eq_left O']
    have I:d=a+b-c:=by linarith
    rw [I];ring
  rw [←sub_nonneg,R]
  exact mul_nonneg (sub_nonneg.mpr L) P

theorem ordered_balanced_spread (a b c d:ℝ) (O:b≤a) (O':d≤c) (E:a+b=c+d) (L:a≤c)
    (n t:ℕ) : generalBalancedScore a b n t≤generalBalancedScore c d n t := by
  unfold generalBalancedScore
  rw [if_pos O,if_pos O']
  apply ordered_score_spread a b c d _ _ _ _ O O' E L
  · exact_mod_cast (show t/2≤t-t/2 by omega)
  · exact_mod_cast (show (n-t)/2≤n-t-(n-t)/2 by omega)
  · positivity
  · positivity

theorem generalBalancedScore_sym (a b:ℝ) (n t:ℕ) :
    generalBalancedScore a b n t=generalBalancedScore b a n t := by
  unfold generalBalancedScore
  by_cases E:a=b
  · rw [E]
  · rcases lt_or_gt_of_ne E with O|O
    · rw [if_neg (not_le.mpr O),if_pos O.le,general_score_swap]
    · rw [if_pos O.le,if_neg (not_le.mpr O),general_score_swap]

theorem maxGeneralScore_sym (a b:ℝ) (n:ℕ) : maxGeneralScore a b n=maxGeneralScore b a n := by
  apply le_antisymm
  · unfold maxGeneralScore at ⊢
    rw [generalBalancedScore_sym a b]
    exact maxGeneralScore_bound b a n _ (Nat.le_of_lt_succ (generalOptimalTotal a b n).isLt)
  · unfold maxGeneralScore at ⊢
    rw [generalBalancedScore_sym b a]
    exact maxGeneralScore_bound a b n _ (Nat.le_of_lt_succ (generalOptimalTotal b a n).isLt)

theorem generalValue_sym (a b:ℝ) (n:ℕ) : generalValue a b n=generalValue b a n := by
  unfold generalValue
  rw [maxGeneralScore_sym]

theorem ordered_value_spread (a b c d:ℝ) (O:b≤a) (O':d≤c) (E:a+b=c+d) (L:a≤c)
    (n:ℕ) : generalValue a b n≤generalValue c d n := by
  unfold generalValue
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add_left
  let t:ℕ:=(generalOptimalTotal a b n).val
  exact (ordered_balanced_spread a b c d O O' E L n t).trans
    (maxGeneralScore_bound c d n t (Nat.le_of_lt_succ (generalOptimalTotal a b n).isLt))

theorem fixedTV_finite (r a b:ℝ) (R:0≤r) (R':r≤1)
    (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:a+b=1+r) (n:ℕ) :
    generalValue ((1+r)/2) ((1+r)/2) n≤generalValue a b n ∧
    generalValue a b n≤generalValue 1 r n := by
  rcases le_total b a with O|O
  · exact ⟨ordered_value_spread _ _ a b le_rfl O (by linarith) (by linarith) n,
      ordered_value_spread a b 1 r O R' (by linarith) A' n⟩
  · rw [generalValue_sym a b]
    exact ⟨ordered_value_spread _ _ b a le_rfl O (by linarith) (by linarith) n,
      ordered_value_spread b a 1 r O R' (by linarith) B' n⟩

#print axioms ordered_score_spread
#print axioms generalValue_sym
#print axioms fixedTV_finite
end
end DecisionNoisyFeedback
