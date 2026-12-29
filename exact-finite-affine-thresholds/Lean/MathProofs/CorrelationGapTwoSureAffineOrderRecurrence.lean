import MathProofs.CorrelationGapTwoSureAffineSubsetLaw
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0

variable {ι:Type*} [DecidableEq ι]

theorem sum_erase_powerset (S:Finset ι)(f:Finset ι→ℝ):
    (∑i∈S,∑T∈(S.erase i).powerset,f T)=
      ∑T∈S.powerset,((S.card-T.card:ℕ):ℝ)*f T:=by
  have E(i:ι):(S.erase i).powerset=S.powerset.filter (fun T=>i∉T):=by
    ext T
    simp [mem_powerset,subset_erase]
  simp_rw [E,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [←sum_filter]
  have F:S.filter (fun i=>i∉T)=S \ T:=by ext i; simp
  rw [F,sum_const,card_sdiff (mem_powerset.mp hT),nsmul_eq_mul]

theorem betaWeight_end (k:ℕ):((k:ℝ)+1)*betaWeight k 0=1:=by
  unfold betaWeight
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,Nat.add_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
  have K:(k.factorial:ℝ)≠0:=by positivity
  have H:(k:ℝ)+1≠0:=by positivity
  field_simp [K,H]

theorem betaWeight_drop (k j:ℕ):
    ((k:ℝ)+((j:ℝ)+1)+1)*betaWeight k (j+1)=((j:ℝ)+1)*betaWeight k j:=by
  unfold betaWeight
  have E:k+(j+1)+1=(k+j+1)+1:=by omega
  rw [E,Nat.factorial_succ (k+j+1),Nat.factorial_succ j]
  push_cast
  have F:((k+j+1).factorial:ℝ)≠0:=by positivity
  have G:(k:ℝ)+j+1+1≠0:=by positivity
  field_simp [F,G]
  <;> ring

/-- Count a suffix T of the affine labels when the first non-affine label
arrives; offset 0 is one sure label, offset 1 is either of two specified
sure labels. The coefficient is its uniform labelled-order probability. -/
def suffixAvg (offset:ℕ)(S:Finset ι)(f:Finset ι→ℝ):ℝ:=
  ∑T∈S.powerset,betaWeight (T.card+offset) (S.card-T.card)*f T

/-- Exact first-step decomposition; each proper suffix T occurs in
exactly |S|-|T| affine-first branches. -/
theorem suffix_rec (offset:ℕ)(S:Finset ι)(f:Finset ι→ℝ):
    ((S.card:ℝ)+(offset:ℝ)+1)*suffixAvg offset S f=
      f S+∑i∈S,suffixAvg offset (S.erase i) f:=by
  have L:(∑i∈S,suffixAvg offset (S.erase i) f)=
      ∑T∈S.powerset,((S.card-T.card:ℕ):ℝ)*
        (betaWeight (T.card+offset) (S.card-1-T.card)*f T):=by
    calc
      _ = ∑i∈S,∑T∈(S.erase i).powerset,betaWeight (T.card+offset) (S.card-1-T.card)*f T :=by
        apply sum_congr rfl
        intro i hi
        unfold suffixAvg
        rw [card_erase_of_mem hi]
      _ = _ := sum_erase_powerset _ _
  rw [L]
  unfold suffixAvg
  rw [mul_sum]
  have P:∀T∈S.powerset,((S.card:ℝ)+(offset:ℝ)+1)*
      (betaWeight (T.card+offset) (S.card-T.card)*f T)=
      ((S.card-T.card:ℕ):ℝ)*(betaWeight (T.card+offset) (S.card-1-T.card)*f T)+
        (if T=S then f S else 0):=by
    intro T hT
    have H:=mem_powerset.mp hT
    by_cases Q:T=S
    · subst T
      rw [if_pos rfl,Nat.sub_self,Nat.cast_zero,zero_mul,zero_add]
      have E:=betaWeight_end (S.card+offset)
      push_cast at E
      linarith only [congrArg (fun x:ℝ=>x*f S) E]
    · have ltT:T.card<S.card:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨H,Q⟩)
      have N:S.card-T.card=(S.card-1-T.card)+1:=by omega
      have K:S.card=T.card+(S.card-1-T.card)+1:=by omega
      have E:=betaWeight_drop (T.card+offset) (S.card-1-T.card)
      rw [←N] at E
      have Ke:(S.card:ℝ)=(T.card:ℝ)+(S.card-1-T.card:ℕ)+1:=by exact_mod_cast K
      rw [if_neg Q,add_zero]
      have X:((S.card:ℝ)+(offset:ℝ)+1)*betaWeight (T.card+offset) (S.card-T.card)=
        ((S.card-T.card:ℕ):ℝ)*betaWeight (T.card+offset) (S.card-1-T.card):=by
        have Ne:((S.card-T.card:ℕ):ℝ)=(S.card-1-T.card:ℕ)+1:=by exact_mod_cast N
        push_cast at E
        rw [Ne]
        linarith only [E,congrArg (fun x:ℝ=>x*betaWeight (T.card+offset) (S.card-T.card)) Ke]
      linarith only [congrArg (fun x:ℝ=>x*f T) X]
  rw [sum_congr rfl P,sum_add_distrib]
  have M:S∈S.powerset:=mem_powerset.mpr (Subset.rfl)
  simp [M,add_comm]

/-- First-step equations uniquely determine payoffs by finite-cardinality
induction. No distributional or independence assumption is hidden here. -/
theorem recurrence_unique (offset:ℕ)(F G:Finset ι→ℝ)(a:ι→ℝ)(b:Finset ι→ℝ)
    (HF:∀S,((S.card:ℝ)+(offset:ℝ)+1)*F S=b S+∑i∈S,(a i+F (S.erase i)))
    (HG:∀S,((S.card:ℝ)+(offset:ℝ)+1)*G S=b S+∑i∈S,(a i+G (S.erase i))):
    ∀S,F S=G S:=by
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    have E:(∑i∈S,(a i+F (S.erase i)))=∑i∈S,(a i+G (S.erase i)):=by
      apply sum_congr rfl
      intro i hi
      rw [ih (S.erase i) (erase_ssubset hi)]
    have X:=HF S
    rw [E,←HG] at X
    have D:0<((S.card:ℝ)+(offset:ℝ)+1):=by positivity
    exact (mul_left_cancel₀ (ne_of_gt D)) X

/-- The suffix-observation payoff from each specified first sure label:
the uniform next-label rule contributes f(S) when that label appears,
zero for the other distinguished labels, and recurses after an affine
label. This recurrence characterizes the exact law for all test functions. -/
theorem labelled_suffix_law (o:ℕ)(f X:Finset ι→ℝ)
    (HX:∀S,((S.card:ℝ)+(o:ℝ)+1)*X S=f S+∑i∈S,X (S.erase i)):
    ∀S,X S=suffixAvg o S f:=by
  apply recurrence_unique o X (fun S=>suffixAvg o S f) (fun _=>0) f
  · intro S;simpa using HX S
  · intro S;simpa using suffix_rec o S f

#print axioms labelled_suffix_law
#print axioms suffix_rec
#print axioms recurrence_unique
end
end MathProofs.TwoSureAffineEnvelope
