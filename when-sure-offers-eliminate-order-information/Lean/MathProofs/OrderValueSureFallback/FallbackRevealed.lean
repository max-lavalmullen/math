import MathProofs.OrderValueSureFallback.FallbackDelete
namespace Fallback
open OrderValue ManySure Finset
noncomputable section

def avg {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : List ι→ℝ) :=
  (∑ L∈ps S,f L)/(S.card.factorial:ℝ)

theorem avg_last_mul {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : List ι→ℝ) :
    avg S f*(S.card:ℝ)=∑ i∈S,avg (S.erase i) (fun L=>f (L++[i])) := by
  by_cases H:S.Nonempty
  · have c:=card_pos.mpr H
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt c)
    have E : ∀ i∈S, (S.erase i).card=k := by intro i hi;rw [card_erase_of_mem hi,hk];omega
    unfold avg
    rw [sum_last S H, hk,Nat.factorial_succ]
    push_cast
    have P : (k.factorial:ℝ)≠0:=by positivity
    have Q : (k:ℝ)+1≠0:=by positivity
    rw [show (∑ i∈S,∑ L∈ps (S.erase i),f (L++[i]))/(((k:ℝ)+1)*(k.factorial:ℝ))*((k:ℝ)+1)=
       (∑ i∈S,∑ L∈ps (S.erase i),f (L++[i]))/(k.factorial:ℝ) by field_simp [P,Q] <;> ring]
    rw [sum_div]
    exact sum_congr rfl fun i hi=>by rw [E i hi]
  · have H:=not_nonempty_iff_eq_empty.mp H
    subst S;simp

theorem avg_filter {ι : Type*} [DecidableEq ι] (p : ι→Prop) [DecidablePred p]
    (k : ℕ) (S : Finset ι) (hc:S.card=k) (f : List ι→ℝ) :
    avg S (fun L=>f (L.filter (fun i=>decide (p i))))=avg (S.filter p) f := by
  classical
  induction k generalizing S f with
  | zero=>have h:=card_eq_zero.mp hc;subst S;simp [avg,ps]
  | succ k ih=>
    let T:=S.filter p
    have H := avg_last_mul S (fun L=>f (L.filter (fun i=>decide (p i))))
    have K := avg_last_mul T f
    have J : ∀ i∈S, avg (S.erase i) (fun L=>f ((L++[i]).filter (fun j=>decide (p j))))=
      if p i then avg (T.erase i) (fun L=>f (L++[i])) else avg T f := by
      intro i hi
      have C : (S.erase i).card=k := by rw [card_erase_of_mem hi,hc];omega
      rw [show (fun L=>f ((L++[i]).filter (fun j=>decide (p j))))=
           (fun L=>f (L.filter (fun j=>decide (p j)) ++ ([i]:List ι).filter (fun j=>decide (p j)))) by funext L;rw [List.filter_append]]
      rw [ih (S.erase i) C (fun L=>f (L++([i]:List ι).filter (fun j=>decide (p j)))), filter_erase]
      by_cases hp : p i
      · simp [hp,T]
      · have no : i∉T:=by simp [T,hp]
        simp [hp,←show T=S.filter p from rfl,erase_eq_of_notMem no]
    rw [sum_congr rfl J,sum_ite] at H
    change avg S (fun L=>f (List.filter (fun i=>decide (p i)) L))*(S.card:ℝ)=
        (∑ i∈T,avg (T.erase i) (fun L=>f (L++[i])))+∑ i∈S.filter (fun i=>¬p i),avg T f at H
    rw [←K,sum_const,nsmul_eq_mul] at H
    have C := filter_card_add_filter_neg_card_eq_card (s:=S) p
    have C' : (T.card:ℝ)+((S.filter (fun i=>¬p i)).card:ℝ)=(S.card:ℝ):=by exact_mod_cast C
    have hp : (S.card:ℝ)≠0:=by rw [hc];positivity
    apply mul_right_cancel₀ hp
    calc
      _ = avg T f*(T.card:ℝ)+((S.filter (fun i=>¬p i)).card:ℝ)*avg T f := H
      _ = _ := by rw [←C'];ring

theorem seeded_gap {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : stageOK F)
    (L : List (Fin n)) :
    0≤seeded F 1 L-seeded F 0 L ∧ seeded F 1 L-seeded F 0 L≤1 := by
  induction L with
  | nil=>norm_num [seeded]
  | cons i L ih=>
    simp only [seeded]
    exact ⟨(hF i _ _ (sub_nonneg.mp ih.1)).1,((hF i _ _ (sub_nonneg.mp ih.1)).2).trans ih.2⟩

theorem seeded_delete_ge {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : ∀ i t,1≤t→1≤F i t)
    (L : List (Fin n)) : 1≤seeded F 1 L := by
  induction L with
  | nil=>rfl
  | cons i L ih=>exact hF i _ ih

theorem seeded_delete {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : ∀ i t,1≤t→1≤F i t)
    (p : Fin n→Prop) [DecidablePred p] (sureF : ∀ i,¬p i→F i=sure)
    (L : List (Fin n)) : seeded F 1 L=seeded F 1 (L.filter (fun i=>decide (p i))) := by
  induction L with
  | nil=>rfl
  | cons i L ih=>
    by_cases H:p i
    · simp [List.filter_cons,H,seeded,ih]
    · simp only [seeded,List.filter_cons,decide_eq_false_iff_not.mpr H,Bool.false_eq_true,if_false]
      rw [sureF i H,ih]
      unfold sure;exact max_eq_right (seeded_delete_ge F hF _)

def baseRevealed {n : ℕ} (F : Fin n→ℝ→ℝ) (S : Finset (Fin n)) :=
  avg S (seeded F 1)

theorem baseRevealed_delete {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : ∀ i t,1≤t→1≤F i t)
    (p : Fin n→Prop) [DecidablePred p] (sureF : ∀ i,¬p i→F i=sure)
    (S : Finset (Fin n)) : baseRevealed F S=baseRevealed F (S.filter p) := by
  unfold baseRevealed
  rw [←avg_filter p S.card S rfl (seeded F 1)]
  unfold avg
  congr 1
  exact sum_congr rfl fun L _=>seeded_delete F hF p sureF L

def gapList {n : ℕ} (F : Fin n→ℝ→ℝ) (L : List (Fin n)) :=
  seeded F 1 L-seeded F 0 L

theorem avg_gap_bound {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : stageOK F)
    (p : Fin n→Prop) [DecidablePred p] (sureF : ∀ i,¬p i→F i=sure)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    0≤avg S (gapList F) ∧ avg S (gapList F)≤((S.filter p).card:ℝ)/(S.card:ℝ) := by
  constructor
  · unfold avg
    exact div_nonneg (sum_nonneg fun L _=>(seeded_gap F hF L).1) (by positivity)
  · have C : 0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hS
    apply (le_div_iff₀ C).2
    rw [avg_last_mul]
    have J : ∀ i∈S, avg (S.erase i) (fun L=>gapList F (L++[i]))≤(if p i then (1:ℝ) else 0) := by
      intro i hi
      by_cases H:p i
      · rw [if_pos H]
        unfold avg
        apply (div_le_iff₀ (by positivity)).2
        rw [one_mul,←ps_card]
        have E : ∀ L∈ps (S.erase i), gapList F (L++[i])≤(1:ℝ) := fun L _=>(seeded_gap F hF (L++[i])).2
        simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum E
      · rw [if_neg H]
        have E : ∀ L, gapList F (L++[i])=0 := by
          intro L
          unfold gapList
          rw [seeded_append,seeded_append]
          simp [seeded,sureF i H,sure]
        simp [avg,E]
    apply (sum_le_sum J).trans_eq
    rw [←sum_filter];simp

theorem avg_gap_identity {n : ℕ} (F : Fin n→ℝ→ℝ) (S : Finset (Fin n)) :
    avg S (gapList F)=baseRevealed F S-avg S (revealedStage F) := by
  unfold avg gapList baseRevealed
  rw [sum_sub_distrib,sub_div]
  congr 1
  congr 1
  exact sum_congr rfl fun L _=>(revealed_eq_seeded F L).symm

theorem revealed_uniform_bound {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : stageOK F)
    (hge : ∀ i t,1≤t→1≤F i t)
    (p : Fin n→Prop) [DecidablePred p] (sureF : ∀ i,¬p i→F i=sure)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    0≤baseRevealed F (S.filter p)-avg S (revealedStage F) ∧
    baseRevealed F (S.filter p)-avg S (revealedStage F)≤((S.filter p).card:ℝ)/(S.card:ℝ) := by
  rw [←baseRevealed_delete F hge p sureF S,←avg_gap_identity]
  exact avg_gap_bound F hF p sureF S hS

#print axioms avg_filter
#print axioms revealed_uniform_bound
end
end Fallback
