import MathProofs.DecisionDispatchMomentSynthesis
import MathProofs.DecisionDispatchPowerMoments
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def omitChar (i:J) (x:J→Bool):ℝ:=walsh ({i}:Finset J)ᶜ x
def omitSum (x:J→Bool):ℝ:=∑ i,omitChar i x
theorem omit_char_formula (i:J) (x:J→Bool):omitChar i x=bitSign (x i)*walsh univ x := by
  rw [omitChar,←walsh_complement_product]
  simp [walsh]
theorem omit_char_all_true (i:J):omitChar i (fun _=>true)=1 := by simp [omitChar,walsh,bitSign]
theorem omit_char_single_false (i j:J):
    omitChar i (fun a=>decide (a≠j))=if i=j then 1 else -1 := by
  have H:walsh univ (fun a:J=>decide (a≠j))= -1 := by
    unfold walsh
    rw [←insert_erase (mem_univ j),prod_insert (notMem_erase _ _)]
    rw [show bitSign (decide (j≠j))= -1 by simp [bitSign]]
    have E:(∏ a∈(univ:Finset J).erase j,bitSign (decide (a≠j)))=1:=by
      apply prod_eq_one;intro a ha
      have ha':a≠j:=ne_of_mem_erase ha
      simp [ha',bitSign]
    rw [E,mul_one]
  rw [omit_char_formula,H]
  by_cases e:i=j <;> simp [e,bitSign]
theorem omit_char_has_positive (n:ℕ) (hn:Fintype.card J=2*n+1) (x:J→Bool):
    ∃ i:J,omitChar i x=1 := by
  classical
  by_contra! H
  have allneg(i:J):omitChar i x= -1:=by
    rcases walsh_sign ({i}:Finset J)ᶜ x with Q|Q
    · exact False.elim (H i Q)
    · exact Q
  rcases walsh_sign (univ:Finset J) x with P|P
  · have sign(i:J):bitSign (x i)= -1:=by
      have E:=allneg i;rw [omit_char_formula,P,mul_one] at E;exact E
    have T:walsh univ x=(-1:ℝ)^Fintype.card J:=by simp [walsh,sign]
    rw [hn,pow_succ,pow_mul] at T
    norm_num at T
    linarith
  · have sign(i:J):bitSign (x i)=1:=by
      have E:=allneg i;rw [omit_char_formula,P] at E;linarith
    have T:walsh univ x=1:=by simp [walsh,sign]
    linarith
theorem omit_sum_bounds (n:ℕ) (hn:Fintype.card J=2*n+1) (x:J→Bool):
    -((Fintype.card J:ℝ)-2) ≤ omitSum x ∧ omitSum x ≤ (Fintype.card J:ℝ) := by
  obtain ⟨i,hi⟩:=omit_char_has_positive n hn x
  have lo(j:J):(-1:ℝ) ≤ omitChar j x:=by
    rcases walsh_sign ({j}:Finset J)ᶜ x with H|H <;> change _ ≤ walsh ({j}:Finset J)ᶜ x <;> rw [H] <;> norm_num
  have up(j:J):omitChar j x ≤ 1:=by
    rcases walsh_sign ({j}:Finset J)ᶜ x with H|H <;> change walsh ({j}:Finset J)ᶜ x ≤ _ <;> rw [H] <;> norm_num
  unfold omitSum
  constructor
  · have H:(∑ j∈(univ:Finset J).erase i,(-1:ℝ)) ≤
      ∑ j∈(univ:Finset J).erase i,omitChar j x:=sum_le_sum fun j _=>lo j
    have E: (∑ j∈(univ:Finset J).erase i,omitChar j x)+omitChar i x=∑ j:J,omitChar j x:=sum_erase_add _ _ (mem_univ i)
    simp [card_erase_of_mem (mem_univ i)] at H
    have hp:1 ≤ Fintype.card J:=by omega
    push_cast [Nat.cast_sub hp] at H
    rw [hi] at E
    linarith
  · have H:(∑ j:J,omitChar j x) ≤ ∑ _j:J,(1:ℝ):=sum_le_sum fun j _=>up j
    simpa using H
/-- Positivity of the even density at all patterns bounds the sum of the
remaining omit-one Fourier moments. All-plus and each one-minus pattern
are enough, without assuming symmetry of the original law. -/
theorem odd_envelope_from_positive (c:J→ℝ) (n:ℕ) (hn:Fintype.card J=2*n+1) (hm:1 ≤ n)
    (pos:∀ x:J→Bool,0 ≤ 1+∑ i,c i*omitChar i x):
    -1 ≤ ∑ i,c i ∧ (∑ i,c i) ≤ (Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2) := by
  have H:=pos (fun _=>true)
  simp only [omit_char_all_true,mul_one] at H
  refine ⟨by linarith,?_⟩
  have A(j:J):0 ≤ 1+2*c j-∑ i,c i:=by
    have Z:=pos (fun a=>decide (a≠j))
    simp_rw [omit_char_single_false] at Z
    have E:(∑ i:J,c i*(if i=j then (1:ℝ) else -1))=2*c j-∑ i,c i:=by
      calc
        _=∑ i:J,((if i=j then 2*c i else 0)-c i):=by
          apply sum_congr rfl;intro i _;by_cases h:i=j <;> simp [h] <;> ring
        _=_:=by simp [sum_sub_distrib]
    rw [E] at Z;linarith
  have S:0≤∑ j:J,(1+2*c j-∑ i,c i):=sum_nonneg fun j _=>A j
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,mul_one] at S
  have P:0<(Fintype.card J:ℝ)-2:=by
    have Q:(2:ℝ)<(Fintype.card J:ℝ):=by exact_mod_cast (show 2<Fintype.card J by omega)
    linarith
  apply (le_div_iff₀ P).mpr
  nlinarith
#print axioms omit_char_formula
#print axioms omit_char_all_true
#print axioms omit_char_single_false
#print axioms omit_char_has_positive
#print axioms omit_sum_bounds
#print axioms odd_envelope_from_positive
end
end DecisionDispatch
