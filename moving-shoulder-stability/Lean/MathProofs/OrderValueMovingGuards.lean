import MathProofs.OrderValueMovingBase
namespace OrderValue
open Set
noncomputable section

def movingGuardB (s:ℝ):Fin 8→ℝ:= ![0,5,s,s-1/10,s+1/10,movingHi s,movingHi s-1/10,movingHi s+1/10]
structure MovingBaseFacts (s:ℝ):Prop where
  aLo:(1:ℝ)/2<s
  aHi:s<3/5
  cLo:(6:ℝ)/5<movingHi s
  cHi:movingHi s<13/10
  qLo:(1:ℝ)/5<movingQ s
  qHi:movingQ s<3/10

theorem moving_base_facts (s:ℝ)(al:53/100≤s)(au:s≤56/100):MovingBaseFacts s:=by
  obtain ⟨ql,qu⟩:=moving_weight_bounds s al au
  constructor <;> (try unfold movingHi) <;> linarith

theorem moving_base_bounds (s:ℝ)(h:MovingBaseFacts s):
    (∀ t,0≤t→0≤movingA s t ∧ movingA s t≤t+1) ∧
    (∀ t,0≤t→0≤movingB s t ∧ movingB s t≤t+1) ∧
    (∀ t,0≤t→0≤baseC t ∧ baseC t≤t+1) ∧
    (∀ t,0≤t→0≤baseD t ∧ baseD t≤t+1):=by
  have a0:=h.aLo;have a1:=h.aHi;have c0:=h.cLo;have c1:=h.cHi;have q0:=h.qLo;have q1:=h.qHi
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht;unfold movingA;rw [max_eq_right ht];constructor <;> linarith
  · intro t ht
    unfold movingB
    have H0:0≤max (s) t:=ht.trans (le_max_right _ _)
    have H1:0≤max (movingHi s) t:=ht.trans (le_max_right _ _)
    have E0:max (s) t≤t+s:=max_le (by linarith) (by linarith)
    have E1:max (movingHi s) t≤t+movingHi s:=max_le (by linarith) (by linarith)
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) H0) (mul_nonneg (by linarith) H1)
    · have X:=mul_le_mul_of_nonneg_left E0 (show 0≤1-movingQ s by linarith)
      have Y:=mul_le_mul_of_nonneg_left E1 (show 0≤movingQ s by linarith)
      have Z:(1-movingQ s)*s+movingQ s*movingHi s≤1:=by
        nlinarith only [mul_le_mul_of_nonneg_left (le_of_lt a1) (show 0≤1-movingQ s by linarith),
          mul_le_mul_of_nonneg_left (le_of_lt c1) (show 0≤movingQ s by linarith),q1]
      nlinarith only [X,Y,Z]
  · intro t ht;unfold baseC;exact ⟨ht.trans (le_max_right _ _),max_le (by linarith) (by linarith)⟩
  · intro t ht;unfold baseD;rw [max_eq_right ht];exact ⟨ht,by linarith⟩

theorem moving_guard_bounds (s:ℝ)(h:MovingBaseFacts s):
    (∀ i,0≤guardA i ∧ guardA i≤5) ∧ (∀ i,0≤movingGuardB s i ∧ movingGuardB s i≤5) ∧
    (∀ i,0≤guardC i ∧ guardC i≤5):=by
  have a0:=h.aLo;have a1:=h.aHi;have c0:=h.cLo;have c1:=h.cHi
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [guardA]
  · intro i; fin_cases i <;> simp [movingGuardB] <;> constructor <;> linarith
  · intro i; fin_cases i <;> norm_num [guardC]

theorem moving_guard_separated (s:ℝ)(h:MovingBaseFacts s):
    (∀ i,guardA i=0 ∨ (1:ℝ)/10≤|guardA i-0|) ∧
    (∀ i,movingGuardB s i=s ∨ (1:ℝ)/10≤|movingGuardB s i-s|) ∧
    (∀ i,movingGuardB s i=movingHi s ∨ (1:ℝ)/10≤|movingGuardB s i-movingHi s|) ∧
    (∀ i,guardC i=1 ∨ (1:ℝ)/10≤|guardC i-1|):=by
  have a0:=h.aLo;have a1:=h.aHi;have c0:=h.cLo;have c1:=h.cHi
  refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [guardA,abs_of_nonneg]
  · intro i; fin_cases i
    · right;change (1:ℝ)/10≤|(0:ℝ)-s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(5:ℝ)-s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · left;rfl
    · right;change (1:ℝ)/10≤|(s-1/10)-s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(s+1/10)-s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|movingHi s-s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(movingHi s-1/10)-s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(movingHi s+1/10)-s|
      rw [abs_of_nonneg (by linarith)]
      linarith
  · intro i; fin_cases i
    · right;change (1:ℝ)/10≤|(0:ℝ)-movingHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(5:ℝ)-movingHi s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|s-movingHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(s-1/10)-movingHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(s+1/10)-movingHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · left;rfl
    · right;change (1:ℝ)/10≤|(movingHi s-1/10)-movingHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(movingHi s+1/10)-movingHi s|
      rw [abs_of_nonneg (by linarith)]
      linarith
  · intro i; fin_cases i <;> norm_num [guardC,abs_of_nonneg,abs_of_nonpos]

/-- At the fixed tent breakpoints, the base second difference is
radius times the mass of its corresponding unperturbed atom. -/
theorem moving_tent_values (s:ℝ)(h:MovingBaseFacts s):
    movingA s (-1/10)-2*movingA s 0+movingA s (1/10)=(1:ℝ)/10 ∧
    movingB s (s-1/10)-2*movingB s (s)+movingB s (s+1/10)=(1:ℝ)/10*(1-movingQ s) ∧
    movingB s (movingHi s-1/10)-2*movingB s (movingHi s)+movingB s (movingHi s+1/10)=(1:ℝ)/10*movingQ s ∧
    baseC (1-1/10)-2*baseC 1+baseC (1+1/10)=(1:ℝ)/10:=by
  have a0:=h.aLo;have a1:=h.aHi;have c0:=h.cLo;have c1:=h.cHi
  refine ⟨?_,?_,?_,?_⟩
  · unfold movingA;norm_num [max_eq_left,max_eq_right];ring
  · unfold movingB
    rw [max_eq_left (show s-1/10≤s by linarith),max_eq_left (show s-1/10≤movingHi s by linarith),
      max_self,max_eq_left (show s≤movingHi s by linarith),
      max_eq_right (show s≤s+1/10 by linarith),max_eq_left (show s+1/10≤movingHi s by linarith)]
    ring
  · unfold movingB
    rw [max_eq_right (show s≤movingHi s-1/10 by linarith),max_eq_left (show movingHi s-1/10≤movingHi s by linarith),
      max_eq_right (show s≤movingHi s by linarith),max_self,
      max_eq_right (show s≤movingHi s+1/10 by linarith),max_eq_right (show movingHi s≤movingHi s+1/10 by linarith)]
    ring
  · norm_num [baseC,max_eq_left,max_eq_right]

theorem moving_ghost_values (s:ℝ)(h:MovingBaseFacts s):
    movingA s 5-5=s ∧ movingB s 5-5=0 ∧ baseC 5-5=0:=by
  have a1:=h.aHi;have c1:=h.cHi
  refine ⟨?_,?_,?_⟩
  · unfold movingA;norm_num [max_eq_right] <;> ring
  · unfold movingB;rw [max_eq_right (show s≤5 by linarith),max_eq_right (show movingHi s≤5 by linarith)];ring
  · norm_num [baseC,max_eq_right]


#print axioms moving_base_facts
#print axioms moving_base_bounds
#print axioms moving_guard_separated
#print axioms moving_tent_values
end
end OrderValue
