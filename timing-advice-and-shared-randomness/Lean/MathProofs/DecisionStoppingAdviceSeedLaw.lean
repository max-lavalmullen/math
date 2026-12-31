import MathProofs.DecisionStoppingAdvicePlateauBooks
import MathProofs.DecisionStoppingAdviceMaxWeights
namespace DecisionStoppingAdvice
open Finset
noncomputable section
variable {q d m : ℕ}

abbrev PlateauSeed (q d : ℕ) := Fin (d+1) × Bool × Equiv.Perm (Fin q)
def flagWeight (p : ℝ) (b : Bool) := if b then p else 1-p
def seedWeight (W : Fin (d+1)→ℝ) (p : ℝ) (u : PlateauSeed q d) : ℝ :=
  W u.1*flagWeight p u.2.1/(Fintype.card (Equiv.Perm (Fin q)):ℝ)
def seedDecoder (H : m ≤ q) (M : 0 < m) (u : PlateauSeed q d) :=
  plateauDecoder H M u.1 u.2.1 u.2.2

theorem flagWeight_sum (p : ℝ) : ∑ b,flagWeight p b=1 := by simp [Fintype.sum_bool,flagWeight]
theorem flagWeight_nonneg (p : ℝ) (P : 0 ≤ p) (U : p ≤ 1) (b : Bool) : 0 ≤ flagWeight p b := by cases b <;> simp [flagWeight,P,U]
theorem seedWeight_nonneg (W : Fin (d+1)→ℝ) (WN : ∀ i,0 ≤ W i)
    (p : ℝ) (PN : 0 ≤ p) (PU : p ≤ 1) (u : PlateauSeed q d) : 0 ≤ seedWeight W p u :=
  div_nonneg (mul_nonneg (WN _) (flagWeight_nonneg p PN PU _)) (Nat.cast_nonneg _)

theorem seed_average (W : Fin (d+1)→ℝ) (p : ℝ) (f : PlateauSeed q d→ℝ) :
    (∑ u,seedWeight W p u*f u) =
      ∑ i, W i*(∑ b,flagWeight p b*((∑ s : Equiv.Perm (Fin q), f (i,b,s))/(Fintype.card (Equiv.Perm (Fin q)):ℝ))) := by
  simp only [Fintype.sum_prod_type,seedWeight]
  apply sum_congr rfl;intro i _
  rw [mul_sum]
  apply sum_congr rfl;intro b _
  rw [sum_div,mul_sum,mul_sum]
  apply sum_congr rfl;intro s _
  ring

theorem perm_constant (c : ℝ) :
    (∑ _s : Equiv.Perm (Fin q),c)/(Fintype.card (Equiv.Perm (Fin q)):ℝ)=c := by
  have K : (Fintype.card (Equiv.Perm (Fin q)):ℝ)≠0 := by exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin q))))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ c K

theorem seed_average_const (W : Fin (d+1)→ℝ) (p : ℝ) (f : Fin (d+1)→ℝ) :
    (∑ u : PlateauSeed q d,seedWeight W p u*f u.1)=∑ i,W i*f i := by
  rw [seed_average]
  apply sum_congr rfl;intro i _
  simp_rw [perm_constant]
  rw [←sum_mul,flagWeight_sum,one_mul]

theorem seed_sum (W : Fin (d+1)→ℝ) (WS : ∑ i,W i=1) (p : ℝ) :
    ∑ u : PlateauSeed q d,seedWeight W p u=1 := by
  simpa using (seed_average_const (q:=q) W p (fun _=>1)).trans (by simpa using WS)

theorem split_weight (W : Fin (d+1)→ℝ) (WS : ∑ i,W i=1) (x y : ℝ) :
    (∑ i,W i*(if i=0 then x else y))=W 0*x+(1-W 0)*y := by
  classical
  have T (i : Fin (d+1)) : W i*(if i=0 then x else y)=(if i=0 then W i*(x-y) else 0)+W i*y := by split_ifs <;> ring
  simp_rw [T,sum_add_distrib,←sum_mul,WS]
  simp
  ring

theorem early_inclusion (H : m ≤ q) (M : 0 < m) (W : Fin (d+1)→ℝ)
    (WS : ∑ i,W i=1) (p : ℝ) (k : Fin q) :
    bookInclusion (seedWeight (q:=q) W p) (seedDecoder H M) (earlyEmbed q d k) =
      W 0*((m:ℝ)/q)+(1-W 0)*(((m:ℝ)-p)/q) := by
  unfold bookInclusion
  rw [seed_average]
  have T (i : Fin (d+1)) (b : Bool) :
      (∑ s : Equiv.Perm (Fin q),if earlyEmbed q d k∈pureBook (seedDecoder H M (i,b,s)) then (1:ℝ) else 0)/
        (Fintype.card (Equiv.Perm (Fin q)):ℝ) = ((if special i b then m-1 else m : ℕ):ℝ)/q := by
    simp only [seedDecoder,early_mem H M]
    exact prefix_probability q _ (by split <;> omega) k
  simp_rw [T]
  have Q (i : Fin (d+1)) :
    (∑ b,flagWeight p b*(((if special i b then m-1 else m : ℕ):ℝ)/q)) =
       if i=0 then (m:ℝ)/q else ((m:ℝ)-p)/q := by
    by_cases h : i=0
    · subst i;simp [special,flagWeight,Fintype.sum_bool];ring
    · have V : i.val≠0 := fun v=>h (Fin.ext v)
      simp [special,V,h,flagWeight,Fintype.sum_bool,Nat.cast_sub (by omega : 1 ≤ m)]
      ring
  simp_rw [Q]
  exact split_weight W WS _ _

theorem early_early (H : m ≤ q) (M : 0 < m) (W : Fin (d+1)→ℝ) (p : ℝ) (k : Fin q) :
    bookEarly (seedWeight (q:=q) W p) (seedDecoder H M) (earlyEmbed q d k)=0 := by
  unfold bookEarly
  apply sum_eq_zero;intro u _
  rw [seedDecoder,plateauDecoder_last]
  have T : ¬topDate q u.1<earlyEmbed q d k := by
    change ¬q+u.1.val < k.val;omega
  simp [T]

theorem top_inclusion (H : m ≤ q) (M : 0 < m) (W : Fin (d+1)→ℝ)
    (WS : ∑ i,W i=1) (p : ℝ) (l : Fin (d+1)) :
    bookInclusion (seedWeight (q:=q) W p) (seedDecoder H M) (topDate q l) =
      if l=0 then W 0+(1-W 0)*p else W l := by
  unfold bookInclusion
  rw [seed_average]
  simp only [seedDecoder,top_mem H M]
  simp_rw [perm_constant]
  by_cases h : l=0
  · subst l
    have Q (i : Fin (d+1)) :
        (∑ b,flagWeight p b*(if (0:Fin (d+1))=i ∨ (0:Fin (d+1))=0 ∧ special i b then 1 else 0)) =
          if i=0 then 1 else p := by
      by_cases hi : i=0
      · subst i;simp [flagWeight]
      · have V:i.val≠0 := fun v=>hi (Fin.ext v)
        simp [Fintype.sum_bool,flagWeight,special,V,Ne.symm hi,hi]
    calc
      _ = ∑ i,W i*(if i=0 then 1 else p) := by
        apply sum_congr rfl;intro i _;congr 1;simpa only [true_and] using Q i
      _ = _ := by rw [split_weight W WS];simp
  · simp only [h,false_and,or_false,if_false]
    simp_rw [←sum_mul,flagWeight_sum,one_mul]
    rw [sum_eq_single l]
    · simp
    · intro i _ hi;simp [Ne.symm hi]
    · simp

theorem top_early (H : m ≤ q) (M : 0 < m) (W : Fin (d+1)→ℝ) (p : ℝ) (l : Fin (d+1)) :
    bookEarly (seedWeight (q:=q) W p) (seedDecoder H M) (topDate q l)=
      ∑ i,if i < l then W i else 0 := by
  unfold bookEarly
  simp only [seedDecoder,plateauDecoder_last]
  have T (i : Fin (d+1)) : topDate q i < topDate q l ↔ i < l := by
    change q+i.val < q+l.val ↔ i.val < l.val;omega
  simp_rw [T]
  rw [seed_average_const (q:=q) W p (fun i=>if i < l then 1 else 0)]
  apply sum_congr rfl;intro i _;split <;> simp

#print axioms seed_sum
#print axioms early_inclusion
#print axioms early_early
#print axioms top_inclusion
#print axioms top_early
end
end DecisionStoppingAdvice
