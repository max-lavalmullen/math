import MathProofs.OrderValueBaseGrid
namespace OrderValue
open Set
noncomputable section

def guardA:Fin 8→ℝ:= ![0,5,0,1/10,0,0,0,0]
def guardB (s:ℝ):Fin 8→ℝ:= ![0,5,jLo s,jLo s-1/10,jLo s+1/10,jHi s,jHi s-1/10,jHi s+1/10]
def guardC:Fin 8→ℝ:= ![0,5,1,1-1/10,1+1/10,0,0,0]

structure SharpBaseFacts (s:ℝ):Prop where
  aLo:(1:ℝ)/2<jLo s
  aHi:jLo s<3/5
  cLo:(6:ℝ)/5<jHi s
  cHi:jHi s<13/10
  qLo:(1:ℝ)/5<jQ s
  qHi:jQ s<3/10

theorem sharp_base_facts (s:ℝ)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9):SharpBaseFacts s:=by
  constructor <;> simp only [jLo,jHi,jQ] <;> linarith only [sl,su]

theorem base_sqrt_bounds:
    let s:=Real.sqrt (102:ℝ)
    s^2=102 ∧ (10099504938:ℝ)/10^9≤s ∧ s≤(10099504939:ℝ)/10^9:=by
  let s:=Real.sqrt (102:ℝ)
  have ss:0≤s:=Real.sqrt_nonneg _
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  refine ⟨hr,?_,?_⟩
  · by_contra! h
    nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤(10099504938:ℝ)/10^9-s by linarith)]
  · by_contra! h
    nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤s-(10099504939:ℝ)/10^9 by linarith)]

theorem base_bounds (s:ℝ)(h:SharpBaseFacts s):
    (∀ t,0≤t→0≤baseA s t ∧ baseA s t≤t+1) ∧
    (∀ t,0≤t→0≤baseB s t ∧ baseB s t≤t+1) ∧
    (∀ t,0≤t→0≤baseC t ∧ baseC t≤t+1) ∧
    (∀ t,0≤t→0≤baseD t ∧ baseD t≤t+1):=by
  have a0:=h.aLo;have a1:=h.aHi;have c0:=h.cLo;have c1:=h.cHi;have q0:=h.qLo;have q1:=h.qHi
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht;unfold baseA;rw [max_eq_right ht];constructor <;> linarith
  · intro t ht
    unfold baseB
    have H0:0≤max (jLo s) t:=ht.trans (le_max_right _ _)
    have H1:0≤max (jHi s) t:=ht.trans (le_max_right _ _)
    have E0:max (jLo s) t≤t+jLo s:=max_le (by linarith) (by linarith)
    have E1:max (jHi s) t≤t+jHi s:=max_le (by linarith) (by linarith)
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) H0) (mul_nonneg (by linarith) H1)
    · have X:=mul_le_mul_of_nonneg_left E0 (show 0≤1-jQ s by linarith)
      have Y:=mul_le_mul_of_nonneg_left E1 (show 0≤jQ s by linarith)
      have Z:(1-jQ s)*jLo s+jQ s*jHi s≤1:=by
        nlinarith only [mul_le_mul_of_nonneg_left (le_of_lt a1) (show 0≤1-jQ s by linarith),
          mul_le_mul_of_nonneg_left (le_of_lt c1) (show 0≤jQ s by linarith),q1]
      nlinarith only [X,Y,Z]
  · intro t ht;unfold baseC;exact ⟨ht.trans (le_max_right _ _),max_le (by linarith) (by linarith)⟩
  · intro t ht;unfold baseD;rw [max_eq_right ht];exact ⟨ht,by linarith⟩

theorem guard_bounds (s:ℝ)(h:SharpBaseFacts s):
    (∀ i,0≤guardA i ∧ guardA i≤5) ∧ (∀ i,0≤guardB s i ∧ guardB s i≤5) ∧
    (∀ i,0≤guardC i ∧ guardC i≤5):=by
  have a0:=h.aLo;have a1:=h.aHi;have c0:=h.cLo;have c1:=h.cHi
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [guardA]
  · intro i; fin_cases i <;> simp [guardB] <;> constructor <;> linarith
  · intro i; fin_cases i <;> norm_num [guardC]

theorem guard_separated (s:ℝ)(h:SharpBaseFacts s):
    (∀ i,guardA i=0 ∨ (1:ℝ)/10≤|guardA i-0|) ∧
    (∀ i,guardB s i=jLo s ∨ (1:ℝ)/10≤|guardB s i-jLo s|) ∧
    (∀ i,guardB s i=jHi s ∨ (1:ℝ)/10≤|guardB s i-jHi s|) ∧
    (∀ i,guardC i=1 ∨ (1:ℝ)/10≤|guardC i-1|):=by
  have a0:=h.aLo;have a1:=h.aHi;have c0:=h.cLo;have c1:=h.cHi
  refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [guardA,abs_of_nonneg]
  · intro i; fin_cases i
    · right;change (1:ℝ)/10≤|(0:ℝ)-jLo s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(5:ℝ)-jLo s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · left;rfl
    · right;change (1:ℝ)/10≤|(jLo s-1/10)-jLo s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(jLo s+1/10)-jLo s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|jHi s-jLo s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(jHi s-1/10)-jLo s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(jHi s+1/10)-jLo s|
      rw [abs_of_nonneg (by linarith)]
      linarith
  · intro i; fin_cases i
    · right;change (1:ℝ)/10≤|(0:ℝ)-jHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(5:ℝ)-jHi s|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|jLo s-jHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(jLo s-1/10)-jHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(jLo s+1/10)-jHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · left;rfl
    · right;change (1:ℝ)/10≤|(jHi s-1/10)-jHi s|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right;change (1:ℝ)/10≤|(jHi s+1/10)-jHi s|
      rw [abs_of_nonneg (by linarith)]
      linarith
  · intro i; fin_cases i <;> norm_num [guardC,abs_of_nonneg,abs_of_nonpos]

/-- At the fixed tent breakpoints, the base second difference is
radius times the mass of its corresponding unperturbed atom. -/
theorem base_tent_values (s:ℝ)(h:SharpBaseFacts s):
    baseA s (-1/10)-2*baseA s 0+baseA s (1/10)=(1:ℝ)/10 ∧
    baseB s (jLo s-1/10)-2*baseB s (jLo s)+baseB s (jLo s+1/10)=(1:ℝ)/10*(1-jQ s) ∧
    baseB s (jHi s-1/10)-2*baseB s (jHi s)+baseB s (jHi s+1/10)=(1:ℝ)/10*jQ s ∧
    baseC (1-1/10)-2*baseC 1+baseC (1+1/10)=(1:ℝ)/10:=by
  have a0:=h.aLo;have a1:=h.aHi;have c0:=h.cLo;have c1:=h.cHi
  refine ⟨?_,?_,?_,?_⟩
  · unfold baseA;norm_num [max_eq_left,max_eq_right];ring
  · unfold baseB
    rw [max_eq_left (show jLo s-1/10≤jLo s by linarith),max_eq_left (show jLo s-1/10≤jHi s by linarith),
      max_self,max_eq_left (show jLo s≤jHi s by linarith),
      max_eq_right (show jLo s≤jLo s+1/10 by linarith),max_eq_left (show jLo s+1/10≤jHi s by linarith)]
    ring
  · unfold baseB
    rw [max_eq_right (show jLo s≤jHi s-1/10 by linarith),max_eq_left (show jHi s-1/10≤jHi s by linarith),
      max_eq_right (show jLo s≤jHi s by linarith),max_self,
      max_eq_right (show jLo s≤jHi s+1/10 by linarith),max_eq_right (show jHi s≤jHi s+1/10 by linarith)]
    ring
  · norm_num [baseC,max_eq_left,max_eq_right]

theorem base_ghost_values (s:ℝ)(h:SharpBaseFacts s):
    baseA s 5-5=jLo s ∧ baseB s 5-5=0 ∧ baseC 5-5=0:=by
  have a1:=h.aHi;have c1:=h.cHi
  refine ⟨?_,?_,?_⟩
  · unfold baseA;norm_num [max_eq_right] <;> ring
  · unfold baseB;rw [max_eq_right (show jLo s≤5 by linarith),max_eq_right (show jHi s≤5 by linarith)];ring
  · norm_num [baseC,max_eq_right]

#print axioms base_sqrt_bounds
#print axioms base_bounds
#print axioms guard_bounds
#print axioms guard_separated
#print axioms base_tent_values
#print axioms base_ghost_values
end
end OrderValue
