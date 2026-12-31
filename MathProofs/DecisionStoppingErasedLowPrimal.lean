import MathProofs.DecisionStoppingErasedLowMix
import MathProofs.DecisionStoppingErasedAnyMark
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section
variable {m l : ℕ}

def lowSeedWeight (r p : ℝ) (m l : ℕ) (u : Fin (l+1) × Option (Fin m)) : ℝ :=
  lowTailWeight r p m l u.1*lowMarkWeight r p m l u.2

theorem low_seed_sum (r p : ℝ) (WS : ∑ i,lowTailWeight r p m l i=1)
    (VS : ∑ j,lowMarkWeight r p m l j=1) : ∑ u,lowSeedWeight r p m l u=1 := by
  rw [Fintype.sum_prod_type]
  simp only [lowSeedWeight,←mul_sum,VS,mul_one,WS]

theorem low_seed_average (r p : ℝ) (WS : ∑ i,lowTailWeight r p m l i=1)
    (VS : ∑ j,lowMarkWeight r p m l j=1)
    (F : Fin (l+1)→ℝ) (G : Fin (l+1)→Option (Fin m)→ℝ) :
    (∑ u,lowSeedWeight r p m l u*(p*F u.1+(1-p)*G u.1 u.2)) =
      p*(∑ i,lowTailWeight r p m l i*F i)+
      (1-p)*(∑ i,lowTailWeight r p m l i*(∑ j,lowMarkWeight r p m l j*G i j)) := by
  rw [Fintype.sum_prod_type]
  simp only [lowSeedWeight]
  have X (i : Fin (l+1)) (j : Option (Fin m)) :
      lowTailWeight r p m l i*lowMarkWeight r p m l j*(p*F i+(1-p)*G i j)=
        p*(lowTailWeight r p m l i*F i)*lowMarkWeight r p m l j+
        (1-p)*lowTailWeight r p m l i*(lowMarkWeight r p m l j*G i j) := by ring
  have inner (i : Fin (l+1)) :
      (∑ j : Option (Fin m), lowTailWeight r p m l i*lowMarkWeight r p m l j*(p*F i+(1-p)*G i j)) =
        p*(lowTailWeight r p m l i*F i)+(1-p)*(lowTailWeight r p m l i*(∑ j,lowMarkWeight r p m l j*G i j)) := by
    simp_rw [X,sum_add_distrib,←mul_sum,VS,mul_one]
    ring
  simp_rw [inner,sum_add_distrib]
  rw [←mul_sum,←mul_sum]

def singleGain (r : ℝ) (j k : Fin (m+l+1)) : ℝ :=
  (if k=j then 1 else 0)-(r-1)*(if j.val < k.val then 1 else 0)

theorem prefix_gain (r : ℝ) (i : Fin (l+1)) (k : Fin m) :
    (if earlyDate l k∈pureBook (lowBook i) then (1:ℝ) else 0)-
    (r-1)*(if bookLast (lowBook i) < earlyDate l k then 1 else 0)=1 := by
  simp only [lowBook_mem,lowBook_last]
  have K : (earlyDate l k).val < m := k.isLt
  have N : ¬ lateDate m i < earlyDate l k := by intro h;change m+i.val < k.val at h;omega
  simp [K,N]

theorem tail_gain (r : ℝ) (i k : Fin (l+1)) :
    (if lateDate m k∈pureBook (lowBook i) then (1:ℝ) else 0)-
    (r-1)*(if bookLast (lowBook i) < lateDate m k then 1 else 0)=
    singleGain (m:=m) r (lateDate m i) (lateDate m k) := by
  simp only [lowBook_mem,lowBook_last]
  have N : ¬ (lateDate m k).val < m := by change ¬ m+k.val < m;omega
  simp [N,singleGain]

theorem early_single (r : ℝ) (j k : Fin m) :
    singleGain (l:=l) r (earlyDate l j) (earlyDate l k)=
      (if k=j then 1 else 0)-(r-1)*(if j.val < k.val then 1 else 0) := by
  have E : earlyDate l k=earlyDate l j ↔ k=j := by
    constructor
    · intro h;apply Fin.ext;have V:=congrArg Fin.val h;exact V
    · rintro rfl;rfl
  have L : earlyDate l j < earlyDate l k ↔ j.val < k.val := Iff.rfl
  simp [singleGain,E,L]

theorem late_single (r : ℝ) (j k : Fin (l+1)) :
    singleGain (m:=m) r (lateDate m j) (lateDate m k)=
      (if k=j then 1 else 0)-(r-1)*(if j.val < k.val then 1 else 0) := by
  have E : lateDate m k=lateDate m j ↔ k=j := by
    constructor
    · intro h;apply Fin.ext;have V:=congrArg Fin.val h;change m+k.val=m+j.val at V;omega
    · rintro rfl;rfl
  have L : lateDate m j < lateDate m k ↔ j.val < k.val := by change m+j.val < m+k.val ↔ j.val<k.val;omega
  simp [singleGain,E,L]

theorem mark_early_average (r p : ℝ) (i : Fin (l+1)) (k : Fin m) :
    (∑ j,lowMarkWeight r p m l j*singleGain r (lowMark i j) (earlyDate l k)) =
      (earlyEffective r p m (l+1) k.val-(r-1)*∑ j∈range k.val,earlyEffective r p m (l+1) j)/(1-p) := by
  rw [Fintype.sum_option]
  have E : singleGain r (lowMark i none) (earlyDate l k)=0 := by
    change singleGain r (lateDate m i) (earlyDate l k)=0
    have N : earlyDate l k≠lateDate m i := by intro h;have V:=congrArg Fin.val h;change k.val=m+i.val at V;omega
    have L : ¬ lateDate m i < earlyDate l k := by intro h;change m+i.val < k.val at h;omega
    simp [singleGain,N,L]
  rw [E,mul_zero,zero_add]
  simp only [lowMark,early_single,mul_sub,sum_sub_distrib]
  have A : (∑ j : Fin m,lowMarkWeight r p m l (some j)*(if k=j then 1 else 0))=earlyEffective r p m (l+1) k.val/(1-p) := by
    rw [sum_eq_single k]
    · simp [lowMarkWeight]
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  have B : (∑ j : Fin m,lowMarkWeight r p m l (some j)*((r-1)*(if j.val < k.val then 1 else 0))) =
    (r-1)*(∑ j : Fin m,lowMarkWeight r p m l (some j)*(if j.val < k.val then 1 else 0)) := by rw [mul_sum];apply sum_congr rfl;intro j _;ring
  rw [A,B,markWeight_prefix (l:=l)]
  ring

theorem mark_tail_average (r p : ℝ) (i k : Fin (l+1)) :
    (∑ j,lowMarkWeight r p m l j*singleGain r (lowMark i j) (lateDate m k)) =
      (1-earlyTotal r p m (l+1)/(1-p))*singleGain r (lateDate m i) (lateDate m k)-
      (r-1)*(earlyTotal r p m (l+1)/(1-p)) := by
  rw [Fintype.sum_option]
  have E (j : Fin m) : singleGain r (lowMark i (some j)) (lateDate m k)=-(r-1) := by
    change singleGain r (earlyDate l j) (lateDate m k)=-(r-1)
    have N : lateDate m k≠earlyDate l j := by intro h;have V:=congrArg Fin.val h;change m+k.val=j.val at V;omega
    have L : earlyDate l j < lateDate m k := by change j.val < m+k.val;omega
    simp [singleGain,N,L]
  simp_rw [E,←sum_mul]
  simp only [lowMarkWeight,lowMark]
  rw [←sum_div,Fin.sum_univ_eq_sum_range (fun j=>earlyEffective r p m (l+1) j),earlyEffective_sum]
  ring

theorem tail_single_average (r p : ℝ) (k : Fin (l+1)) :
    (∑ i,lowTailWeight r p m l i*singleGain r (lateDate m i) (lateDate m k)) =
      (tailEffective r p m (l+1) k.val-(r-1)*∑ i∈range k.val,tailEffective r p m (l+1) i)/(1-earlyTotal r p m (l+1)) := by
  simp_rw [late_single,mul_sub,sum_sub_distrib]
  have A : (∑ i : Fin (l+1),lowTailWeight r p m l i*(if k=i then 1 else 0))=lowTailWeight r p m l k:=by
    rw [sum_eq_single k]
    · simp
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  have B : (∑ i : Fin (l+1),lowTailWeight r p m l i*((r-1)*(if i.val < k.val then 1 else 0))) =
    (r-1)*(∑ i : Fin (l+1),lowTailWeight r p m l i*(if i.val < k.val then 1 else 0)) := by rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [A,B,lowWeight_prefix,lowTailWeight]
  ring

#print axioms low_seed_average
#print axioms mark_early_average
#print axioms mark_tail_average
#print axioms tail_single_average
end
end DecisionStoppingErasedAdvice
