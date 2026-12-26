import MathProofs.CorrelationGapBlockThreeSecondLoss
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeLattice
noncomputable section
set_option maxHeartbeats 1500000

theorem adjacent_eq_zero (a:ℤ)(H:(a:ℝ)*((a:ℝ)-1)=0):a=0∨a=1:=by
  rcases mul_eq_zero.mp H with H|H
  · left;exact_mod_cast H
  · right
    have E:(a:ℝ)=1:=by linarith
    exact_mod_cast E

theorem negative_adjacent_eq_zero (a:ℤ)(H:(a:ℝ)*((a:ℝ)+1)=0):a=0∨a= -1:=by
  rcases mul_eq_zero.mp H with H|H
  · left;exact_mod_cast H
  · right
    have E:(a:ℝ)= -1:=by linarith
    exact_mod_cast E

theorem lattice_zero_equality (a b c:ℤ)
    (H:Q a b c= -(49/324)*((a:ℝ)+b+c)):
    (a=0∨a= -1) ∧ (b=0∨b= -1) ∧ (c=0∨c= -1) ∧ (a+b+c=0∨a+b+c= -1):=by
  have A:=integer_negative_adjacent a
  have B:=integer_negative_adjacent b
  have C:=integer_negative_adjacent c
  have S:=integer_negative_adjacent (a+b+c)
  push_cast at S
  unfold Q at H
  refine ⟨negative_adjacent_eq_zero a ?_,negative_adjacent_eq_zero b ?_,
    negative_adjacent_eq_zero c ?_,negative_adjacent_eq_zero (a+b+c) ?_⟩
  all_goals push_cast; nlinarith only [H,A,B,C,S]

theorem lattice_one_equality (a b c:ℤ)
    (H:Q ((a:ℝ)-1/3) ((b:ℝ)-1/3) ((c:ℝ)-1/3)=25/324+(1/324)*((a:ℝ)+b+c-1)):
    (a=0∨a=1) ∧ (b=0∨b=1) ∧ (c=0∨c=1) ∧ (a+b+c=1∨a+b+c=0):=by
  have A:=integer_adjacent a
  have B:=integer_adjacent b
  have C:=integer_adjacent c
  have S:=integer_negative_adjacent (a+b+c-1)
  push_cast at S
  unfold Q at H
  have Z: (a+b+c-1:ℤ)=0∨(a+b+c-1:ℤ)= -1:=negative_adjacent_eq_zero _ (by push_cast;nlinarith only [H,A,B,C,S])
  refine ⟨adjacent_eq_zero a (by nlinarith only [H,A,B,C,S]),adjacent_eq_zero b (by nlinarith only [H,A,B,C,S]),
    adjacent_eq_zero c (by nlinarith only [H,A,B,C,S]),?_⟩
  rcases Z with Z|Z <;> omega

theorem lattice_two_equality (a b c:ℤ)
    (H:Q ((a:ℝ)-2/3) ((b:ℝ)-2/3) ((c:ℝ)-2/3)=25/324-(2/27)*((a:ℝ)+b+c-2)):
    (a=0∨a=1) ∧ (b=0∨b=1) ∧ (c=0∨c=1) ∧ (a+b+c=2∨a+b+c=1):=by
  have A:=integer_adjacent a
  have B:=integer_adjacent b
  have C:=integer_adjacent c
  have S:=integer_negative_adjacent (a+b+c-2)
  push_cast at S
  unfold Q at H
  have Z: (a+b+c-2:ℤ)=0∨(a+b+c-2:ℤ)= -1:=negative_adjacent_eq_zero _ (by push_cast;nlinarith only [H,A,B,C,S])
  refine ⟨adjacent_eq_zero a (by nlinarith only [H,A,B,C,S]),adjacent_eq_zero b (by nlinarith only [H,A,B,C,S]),
    adjacent_eq_zero c (by nlinarith only [H,A,B,C,S]),?_⟩
  rcases Z with Z|Z <;> omega

def latticePoint (r:Fin 3)(a b c:ℤ):Fin 3→ℝ:=
  ![(a:ℝ)-(r.val:ℝ)/3,(b:ℝ)-(r.val:ℝ)/3,(c:ℝ)-(r.val:ℝ)/3]

def gap (r:Fin 3)(a b c:ℤ):ℝ:=
  q3 (latticePoint r a b c)-residueIntercept r.val-residueSlope r.val*sum3 (latticePoint r a b c)

theorem lattice_gap_nonneg (r:Fin 3)(a b c:ℤ):0≤gap r a b c:=by
  fin_cases r
  · have H:=lattice_zero a b c
    simp [gap,q3,latticePoint,sum3,residueIntercept,residueSlope,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    linarith only [H]
  · have H:=lattice_one a b c
    simp [gap,q3,latticePoint,sum3,residueIntercept,residueSlope,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    linarith only [H]
  · have H:=lattice_two a b c
    simp [gap,q3,latticePoint,sum3,residueIntercept,residueSlope,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    linarith only [H]

theorem lattice_gap_zero (r:Fin 3)(a b c:ℤ)(H:gap r a b c=0):
    ∃j:Fin 3,latticePoint r a b c=(fun i=>lowOffset r (i+j)) ∨
      latticePoint r a b c=(fun i=>highOffset r (i+j)):=by
  fin_cases r
  · have E:Q a b c= -(49/324)*((a:ℝ)+b+c):=by
      simp [gap,q3,latticePoint,sum3,residueIntercept,residueSlope,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at H
      linarith only [H]
    obtain ⟨A,B,C,S⟩:=lattice_zero_equality a b c E
    rcases A with A|A <;> rcases B with B|B <;> rcases C with C|C <;> subst a <;> subst b <;> subst c
    all_goals try (exfalso; omega)
    · refine ⟨0,Or.inr ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨1,Or.inl ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨2,Or.inl ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨0,Or.inl ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · have E:Q ((a:ℝ)-1/3) ((b:ℝ)-1/3) ((c:ℝ)-1/3)=25/324+(1/324)*((a:ℝ)+b+c-1):=by
      simp [gap,q3,latticePoint,sum3,residueIntercept,residueSlope,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at H
      linarith only [H]
    obtain ⟨A,B,C,S⟩:=lattice_one_equality a b c E
    rcases A with A|A <;> rcases B with B|B <;> rcases C with C|C <;> subst a <;> subst b <;> subst c
    all_goals try (exfalso; omega)
    · refine ⟨0,Or.inl ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨1,Or.inr ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨2,Or.inr ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨0,Or.inr ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · have E:Q ((a:ℝ)-2/3) ((b:ℝ)-2/3) ((c:ℝ)-2/3)=25/324-(2/27)*((a:ℝ)+b+c-2):=by
      simp [gap,q3,latticePoint,sum3,residueIntercept,residueSlope,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at H
      linarith only [H]
    obtain ⟨A,B,C,S⟩:=lattice_two_equality a b c E
    rcases A with A|A <;> rcases B with B|B <;> rcases C with C|C <;> subst a <;> subst b <;> subst c
    all_goals try (exfalso; omega)
    · refine ⟨1,Or.inl ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨2,Or.inl ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨2,Or.inr ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨0,Or.inl ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨1,Or.inr ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · refine ⟨0,Or.inr ?_⟩;funext i;fin_cases i <;> norm_num [latticePoint,lowOffset,highOffset,Fin.add_def,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

#print axioms lattice_zero_equality
#print axioms lattice_one_equality
#print axioms lattice_two_equality
#print axioms lattice_gap_nonneg
#print axioms lattice_gap_zero
end
end MathProofs.CorrelationGapBlockThreeExactDual
