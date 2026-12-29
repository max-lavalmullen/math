import MathProofs.CorrelationGapTwoSureAffineOrderRecurrence
import MathProofs.CorrelationGapTwoSureAffineSubsetBound
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0

variable {ι:Type*} [DecidableEq ι]

theorem total_erase (S:Finset ι)(a:ι→ℝ)(i:ι)(hi:i∈S):
    total a (S.erase i)=total a S-a i:=by
  unfold total
  have E:=sum_erase_add S a hi
  linarith only [E]

def payoff (o:ℕ)(S:Finset ι)(a:ι→ℝ)(f:Finset ι→ℝ):ℝ:=
  total a S/((o:ℝ)+2)+suffixAvg o S f

theorem payoff_rec (o:ℕ)(S:Finset ι)(a:ι→ℝ)(f:Finset ι→ℝ):
    ((S.card:ℝ)+(o:ℝ)+1)*payoff o S a f=
       f S+∑i∈S,(a i+payoff o (S.erase i) a f):=by
  have D:((o:ℝ)+2)≠0:=by positivity
  have P:(∑i∈S,(a i+total a (S.erase i)/((o:ℝ)+2)))=
      ((S.card:ℝ)+(o:ℝ)+1)*(total a S/((o:ℝ)+2)):=by
    calc
      _=∑i∈S,(a i+(total a S-a i)/((o:ℝ)+2)):=by
        apply sum_congr rfl
        intro i hi
        rw [total_erase S a i hi]
      _=total a S+((S.card:ℝ)*total a S-total a S)/((o:ℝ)+2):=by
        simp_rw [sum_add_distrib,←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,total]
      _=_:=by field_simp [D];ring
  have Q:=suffix_rec o S f
  unfold payoff
  simp_rw [←add_assoc,sum_add_distrib]
  simp_rw [sum_add_distrib] at P
  linarith only [P,Q]

def oneValue (S:Finset ι)(a:ι→ℝ)(u:ℝ):ℝ:=
  avg (wMask S) (stage (total a S) u (zMask S a))

theorem oneValue_eq_payoff (S:Finset ι)(a:ι→ℝ)(u:ℝ):
    oneValue S a u=payoff 0 S a (fun T=>max u (total a T)):=by
  have E:(stage (total a S) u (zMask S a))=
      (fun T=>total a S-zMask S a T+max u (zMask S a T)):=by
    funext T
    unfold stage pos
    by_cases U:u≤zMask S a T
    · rw [max_eq_right (show u-zMask S a T≤0 by linarith),max_eq_right U]
      ring
    · rw [max_eq_left (show 0≤u-zMask S a T by linarith),max_eq_left (le_of_not_ge U)]
      ring
  unfold oneValue payoff
  rw [E,avg_add,avg_sub,avg_const _ (mask_total S),mask_mean]
  have F:avg (wMask S) (fun T=>max u (zMask S a T))=
      suffixAvg 0 S (fun T=>max u (total a T)):=by
    unfold avg wMask zMask suffixAvg permWeight
    change (∑ T:Masks S,(fun U:Finset ι=>betaWeight U.card (S.card-U.card)*max u (total a U)) T.val)=_
    simpa only [Nat.add_zero] using (Finset.sum_coe_sort S.powerset (fun U:Finset ι=>betaWeight U.card (S.card-U.card)*max u (total a U)))
  rw [F]
  norm_num
  ring

theorem oneValue_rec (S:Finset ι)(a:ι→ℝ)(u:ℝ):
    ((S.card:ℝ)+1)*oneValue S a u=
       max u (total a S)+∑i∈S,(a i+oneValue (S.erase i) a u):=by
  simp_rw [oneValue_eq_payoff]
  simpa using payoff_rec 0 S a (fun T=>max u (total a T))

theorem subsetHidden_eq_payoff (S:Finset ι)(a:ι→ℝ)(u v:ℝ):
    subsetHidden S a u v=payoff 1 S a (fun T=>hiddenOuter T a u v+hiddenOuter T a v u):=by
  unfold subsetHidden payoff suffixAvg outerWeight
  norm_num

theorem subsetRevealed_eq_payoff (S:Finset ι)(a:ι→ℝ)(u v:ℝ):
    subsetRevealed S a u v=payoff 1 S a (fun T=>revealedOuter T a u v+revealedOuter T a v u):=by
  unfold subsetRevealed payoff suffixAvg outerWeight
  norm_num

theorem subsetHidden_rec (S:Finset ι)(a:ι→ℝ)(u v:ℝ):
    ((S.card:ℝ)+2)*subsetHidden S a u v=
      max u (oneValue S a v)+max v (oneValue S a u)+
      ∑i∈S,(a i+subsetHidden (S.erase i) a u v):=by
  simp_rw [subsetHidden_eq_payoff]
  have H:=payoff_rec 1 S a (fun T=>hiddenOuter T a u v+hiddenOuter T a v u)
  norm_num at H
  simpa [hiddenOuter,oneValue,add_assoc,show (1:ℝ)+1=2 by norm_num] using H

theorem subsetRevealed_rec (S:Finset ι)(a:ι→ℝ)(u v:ℝ):
    ((S.card:ℝ)+2)*subsetRevealed S a u v=
      revealedOuter S a u v+revealedOuter S a v u+
      ∑i∈S,(a i+subsetRevealed (S.erase i) a u v):=by
  simp_rw [subsetRevealed_eq_payoff]
  simpa [add_assoc,show (1:ℝ)+1=2 by norm_num] using payoff_rec 1 S a (fun T=>revealedOuter T a u v+revealedOuter T a v u)

/-- Known order with one distinguished sure stage: accumulate a prefix c
until it arrives, then the remaining affine stages contribute their total.
This formula evaluates any test function of that final value. -/
def oneKnown (S:Finset ι)(a:ι→ℝ)(q c:ℝ)(f:ℝ→ℝ):ℝ:=
  suffixAvg 0 S (fun T=>f (c+total a S-total a T+max q (total a T)))

theorem oneKnown_rec (S:Finset ι)(a:ι→ℝ)(q c:ℝ)(f:ℝ→ℝ):
    ((S.card:ℝ)+1)*oneKnown S a q c f=
      f (c+max q (total a S))+∑i∈S,oneKnown (S.erase i) a q (c+a i) f:=by
  let g:Finset ι→ℝ:=fun T=>f (c+total a S-total a T+max q (total a T))
  have E:=suffix_rec 0 S g
  have P:g S=f (c+max q (total a S)):=by
    unfold g
    congr 1
    ring
  have X:(∑i∈S,suffixAvg 0 (S.erase i) g)=
      ∑i∈S,oneKnown (S.erase i) a q (c+a i) f:=by
    apply sum_congr rfl
    intro i hi
    have I:(fun T=>f (c+a i+total a (S.erase i)-total a T+max q (total a T)))=g:=by
      funext T
      unfold g
      rw [total_erase S a i hi]
      congr 1
      ring
    unfold oneKnown
    rw [I]
  rw [P,X] at E
  simpa [oneKnown,g] using E

theorem oneKnown_unique (a:ι→ℝ)(q:ℝ)(f:ℝ→ℝ)(V:Finset ι→ℝ→ℝ)
    (HV:∀S c,((S.card:ℝ)+1)*V S c=
      f (c+max q (total a S))+∑i∈S,V (S.erase i) (c+a i)):
    ∀S c,V S c=oneKnown S a q c f:=by
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    intro c
    have E:(∑i∈S,V (S.erase i) (c+a i))=
        ∑i∈S,oneKnown (S.erase i) a q (c+a i) f:=by
      apply sum_congr rfl
      intro i hi
      rw [ih (S.erase i) (erase_ssubset hi) (c+a i)]
    have X:=HV S c
    rw [E,←oneKnown_rec S a q c f] at X
    exact mul_left_cancel₀ (by positivity : (S.card:ℝ)+1≠0) X

theorem oneKnown_revealedOuter (S:Finset ι)(a:ι→ℝ)(q r:ℝ):
    oneKnown S a r 0 (fun x=>max q x)=revealedOuter S a q r:=by
  unfold oneKnown revealedOuter suffixAvg avg wMask zMask permWeight stage
  change _=(∑ T:Masks S,(fun U:Finset ι=>betaWeight U.card (S.card-U.card)*max q (total a S+pos (r-total a U))) T.val)
  have C:=Finset.sum_coe_sort S.powerset (fun U:Finset ι=>betaWeight U.card (S.card-U.card)*max q (total a S+pos (r-total a U)))
  refine Eq.trans ?_ C.symm
  simp only [Nat.add_zero,zero_add]
  apply sum_congr rfl
  intro T _
  have E:total a S-total a T+max r (total a T)=
      total a S+pos (r-total a T):=by
    unfold pos
    by_cases K:r≤total a T
    · rw [max_eq_right K,max_eq_right (by linarith : r-total a T≤0)]
      ring
    · rw [max_eq_left (le_of_not_ge K),max_eq_left (by linarith : 0≤r-total a T)]
      ring
  rw [E]

/-- Exact payoff semantics: affine-first branches add their increment;
one sure stage uses its threshold against the sum of all still-affine
stages. Two sure stages have the hidden-order Bellman and revealed-order
conditional-average first-step equations. Uniqueness forces the exact
factorial-weight formulas. -/
theorem actual_recognition (a:ι→ℝ)(u v:ℝ)
    (M:Finset ι→ℝ→ℝ)(H R:Finset ι→ℝ)
    (HM:∀S q,((S.card:ℝ)+1)*M S q=max q (total a S)+∑i∈S,(a i+M (S.erase i) q))
    (HH:∀S,((S.card:ℝ)+2)*H S=max u (M S v)+max v (M S u)+∑i∈S,(a i+H (S.erase i)))
    (HR:∀S,((S.card:ℝ)+2)*R S=revealedOuter S a u v+revealedOuter S a v u+∑i∈S,(a i+R (S.erase i))):
    (∀S q,M S q=oneValue S a q) ∧ (∀S,H S=subsetHidden S a u v) ∧ (∀S,R S=subsetRevealed S a u v):=by
  have M0(S:Finset ι)(q:ℝ):M S q=oneValue S a q:=by
    apply recurrence_unique 0 (fun T=>M T q) (fun T=>oneValue T a q) a (fun T=>max q (total a T))
    · intro T;simpa using HM T q
    · intro T;simpa using oneValue_rec T a q
  refine ⟨M0,?_,?_⟩
  · apply recurrence_unique 1 H (fun T=>subsetHidden T a u v) a
      (fun T=>max u (oneValue T a v)+max v (oneValue T a u))
    · intro T;simpa [M0,add_assoc,show (1:ℝ)+1=2 by norm_num] using HH T
    · intro T;simpa [add_assoc,show (1:ℝ)+1=2 by norm_num] using subsetHidden_rec T a u v
  · apply recurrence_unique 1 R (fun T=>subsetRevealed T a u v) a
      (fun T=>revealedOuter T a u v+revealedOuter T a v u)
    · intro T;simpa [add_assoc,show (1:ℝ)+1=2 by norm_num] using HR T
    · intro T;simpa [add_assoc,show (1:ℝ)+1=2 by norm_num] using subsetRevealed_rec T a u v

#print axioms payoff_rec
#print axioms oneValue_rec
#print axioms subsetHidden_rec
#print axioms subsetRevealed_rec
#print axioms actual_recognition
#print axioms oneKnown_rec
#print axioms oneKnown_unique
#print axioms oneKnown_revealedOuter
end
end MathProofs.TwoSureAffineEnvelope
