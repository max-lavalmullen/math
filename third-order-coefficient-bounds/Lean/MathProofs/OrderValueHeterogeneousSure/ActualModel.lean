import MathProofs.OrderValueHeterogeneousSure.ActualBase
import MathProofs.OrderValueHeterogeneousSure.Recurrence
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

def oneRandomStages {n:ℕ}(F:ℝ→ℝ)(c:Fin n→NNReal)(x:Fin n)(i:Fin n)(t:ℝ):ℝ:=
  if i=x then F t else max (c i:ℝ) t

theorem top_insert {α:Type*}[DecidableEq α](c:α→NNReal)(S:Finset α)(i:α):
    top c (insert i S)=max (c i:ℝ) (top c S):=by
  unfold top
  rw [Finset.sup_insert]
  change ((max (c i) (S.sup c):NNReal):ℝ)=max (c i:ℝ) (S.sup c:NNReal)
  exact NNReal.coe_max _ _

theorem deterministic_hid {n:ℕ}(F:ℝ→ℝ)(c:Fin n→NNReal)(x:Fin n)
    (S:Finset (Fin n))(hx:x∉S):
    hidSet (oneRandomStages F c x) S=top c S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h0:S=∅
    · subst S; rw [top_empty,hidSet_empty]
    · have hne:S.Nonempty:=nonempty_iff_ne_empty.mpr h0
      have E:=hidSet_head (oneRandomStages F c x) S hne
      have W:(∑ i∈S,oneRandomStages F c x i (hidSet (oneRandomStages F c x) (S.erase i)))=
          (S.card:ℝ)*top c S:=by
        calc
          _=∑ i∈S,top c S:=by
            apply sum_congr rfl
            intro i hi
            have I:=ih (S.erase i) (erase_ssubset hi) (fun h=>hx (mem_of_mem_erase h))
            have ix:i≠x:=fun e=>hx (e ▸ hi)
            rw [I,oneRandomStages,if_neg ix,←top_insert,insert_erase hi]
          _=_:=by simp
      rw [W] at E
      exact mul_left_cancel₀ (by exact_mod_cast (card_pos.mpr hne).ne') E

theorem deterministic_revealed {n:ℕ}(F:ℝ→ℝ)(c:Fin n→NNReal)(x:Fin n)
    (L:List (Fin n))(hx:x∉L):
    revealedStage (oneRandomStages F c x) L=top c L.toFinset:=by
  induction L with
  | nil=>simp [revealedStage,top]
  | cons i L ih=>
    have hix:i≠x:=fun e=>hx (by simp [e])
    have hL:x∉L:=fun h=>hx (by simp [h])
    simp [revealedStage,oneRandomStages,hix,ih hL,top_insert]

theorem deterministic_revTest {n:ℕ}(F:ℝ→ℝ)(c:Fin n→NNReal)(x:Fin n)
    (g:ℝ→ℝ)(S:Finset (Fin n))(hx:x∉S):
    revTest (oneRandomStages F c x) g S=g (top c S):=by
  have E:revTest (oneRandomStages F c x) g S=
      revTest (oneRandomStages F c x) (fun _=>g (top c S)) S:=by
    apply revTest_congr
    intro L hL
    have P:=List.mem_permutations.mp hL
    have Q:L.toFinset=S:=by
      ext i
      simpa only [List.mem_toFinset,mem_toList] using P.mem_iff (a:=i)
    rw [deterministic_revealed F c x L (fun h=>hx (by simpa using P.mem_iff.mp h)),Q]
  rw [E,revTest_const]

theorem revealed_ge_sure {n:ℕ}(F:ℝ→ℝ)(hF:StageShape F)(c:Fin n→NNReal)(x b:Fin n)
    (bx:b≠x)(L:List (Fin n))(hb:b∈L):
    (c b:ℝ)≤revealedStage (oneRandomStages F c x) L:=by
  induction L with
  | nil=>simp at hb
  | cons i L ih=>
    by_cases e:i=b
    · subst i; simp [revealedStage,oneRandomStages,bx]
    · have hL:b∈L:=by simpa [e,Ne.symm e] using hb
      have I:=ih hL
      by_cases hix:i=x
      · rw [revealedStage,oneRandomStages,if_pos hix]
        exact I.trans (hF.lower _)
      · rw [revealedStage,oneRandomStages,if_neg hix]
        exact I.trans (le_max_right _ _)

theorem top_with_high {n:ℕ}(c:Fin n→NNReal)(b:Fin n)(S:Finset (Fin n))
    (bounds:∀ i∈S,(c i:ℝ)≤(c b:ℝ)):
    top c (insert b S)=c b:=by
  rw [top_insert,max_eq_left (top_le c (NNReal.coe_nonneg _) bounds)]

theorem card_insert_real {α:Type*}[DecidableEq α](S:Finset α)(i:α)(hi:i∉S):
    ((insert i S).card:ℝ)=(S.card:ℝ)+1:=by rw [card_insert_of_notMem hi,Nat.cast_succ]

theorem erase_insert_comm_of_ne {α:Type*}[DecidableEq α](S:Finset α)(a i:α)(h:i≠a):
    (insert a S).erase i=insert a (S.erase i):=by
  ext j
  simp only [mem_erase,mem_insert]
  by_cases hj:j=a <;> by_cases ji:j=i <;> simp_all

theorem erase_insert_self {α:Type*}[DecidableEq α](S:Finset α)(a:α)(h:a∉S):
    (insert a S).erase a=S:=by simp [h]

/-- Lift the scalar recurrences to exact label-set Bellman and uniform
permutation averages, for one random label and a distinguished highest
sure label. -/
def actualRecurrences {n:ℕ}(F:ℝ→ℝ)(hF:StageShape F)(c:Fin n→NNReal)
    (x b:Fin n)(bx:b≠x)(U:Finset (Fin n))(xu:x∉U)(bu:b∉U)
    (bounds:∀ i∈U,(c i:ℝ)≤(c b:ℝ)):Recurrences F c (c b:ℝ) U where
  H S:=hidSet (oneRandomStages F c x) (insert x S)
  R S:=revTest (oneRandomStages F c x) (max (c b:ℝ)) (insert x S)
  HB S:=hidSet (oneRandomStages F c x) (insert b (insert x S))
  RB S:=revTest (oneRandomStages F c x) id (insert b (insert x S))
  h_rec:=by
    intro S hs
    have hx:x∉S:=fun h=>xu (hs h)
    have E:=hidSet_head (oneRandomStages F c x) (insert x S) (insert_nonempty _ _)
    rw [card_insert_real S x hx,sum_insert hx,erase_insert_self S x hx,oneRandomStages,if_pos rfl,deterministic_hid F c x S hx] at E
    rw [E]
    congr 1
    apply sum_congr rfl
    intro i hi
    have ix:i≠x:=fun e=>hx (e ▸ hi)
    rw [oneRandomStages,if_neg ix,erase_insert_comm_of_ne S x i ix]
  r_rec:=by
    intro S hs
    have hx:x∉S:=fun h=>xu (hs h)
    have E:=revTest_head (oneRandomStages F c x) (max (c b:ℝ)) (insert x S) (insert_nonempty _ _)
    rw [card_insert_real S x hx,sum_insert hx,erase_insert_self S x hx,deterministic_revTest F c x _ S hx] at E
    simp only [oneRandomStages,if_pos rfl] at E
    rw [E]
    congr 1
    apply sum_congr rfl
    intro i hi
    have ix:i≠x:=fun e=>hx (e ▸ hi)
    rw [erase_insert_comm_of_ne S x i ix]
    apply revTest_congr
    intro L hL
    simp only [if_neg ix]
    rw [←max_assoc,max_eq_left (bounds i (hs hi))]
  hb_rec:=by
    intro S hs
    have hx:x∉S:=fun h=>xu (hs h)
    have hb:b∉S:=fun h=>bu (hs h)
    have hb':b∉insert x S:=by simp [bx,hb]
    have hx':x∉insert b S:=by simp [Ne.symm bx,hx]
    have E:=hidSet_head (oneRandomStages F c x) (insert b (insert x S)) (insert_nonempty _ _)
    rw [card_insert_real _ b hb',card_insert_real _ x hx,sum_insert hb',sum_insert hx,
      erase_insert_self _ b hb',oneRandomStages,if_neg bx,
      erase_insert_comm_of_ne _ b x (Ne.symm bx),erase_insert_self S x hx,oneRandomStages,if_pos rfl,
      deterministic_hid F c x (insert b S) hx',top_with_high c b S (fun i hi=>bounds i (hs hi))] at E
    rw [show (S.card:ℝ)+1+1=(S.card:ℝ)+2 by ring] at E
    have W:(∑ i∈S,oneRandomStages F c x i (hidSet (oneRandomStages F c x) ((insert b (insert x S)).erase i)))=
        ∑ i∈S,max (c i:ℝ) (hidSet (oneRandomStages F c x) (insert b (insert x (S.erase i)))):=by
      apply sum_congr rfl
      intro i hi
      have ix:i≠x:=fun e=>hx (e ▸ hi)
      have ib:i≠b:=fun e=>hb (e ▸ hi)
      rw [oneRandomStages,if_neg ix,erase_insert_comm_of_ne _ b i ib,erase_insert_comm_of_ne _ x i ix]
    rw [W] at E
    linarith only [E]
  rb_rec:=by
    intro S hs
    have hx:x∉S:=fun h=>xu (hs h)
    have hb:b∉S:=fun h=>bu (hs h)
    have hb':b∉insert x S:=by simp [bx,hb]
    have hx':x∉insert b S:=by simp [Ne.symm bx,hx]
    have E:=revTest_head (oneRandomStages F c x) id (insert b (insert x S)) (insert_nonempty _ _)
    rw [card_insert_real _ b hb',card_insert_real _ x hx,sum_insert hb',sum_insert hx,
      erase_insert_self _ b hb',erase_insert_comm_of_ne _ b x (Ne.symm bx),erase_insert_self S x hx,
      deterministic_revTest F c x _ (insert b S) hx',top_with_high c b S (fun i hi=>bounds i (hs hi))] at E
    simp only [oneRandomStages,if_pos rfl,if_neg bx,id_eq] at E
    rw [show (S.card:ℝ)+1+1=(S.card:ℝ)+2 by ring] at E
    simp only [ite_true] at E
    have W:(∑ i∈S,revTest (oneRandomStages F c x) (fun t=>if i=x then F t else max (c i:ℝ) t)
          ((insert b (insert x S)).erase i))=
        ∑ i∈S,revTest (oneRandomStages F c x) id (insert b (insert x (S.erase i))):=by
      apply sum_congr rfl
      intro i hi
      have ix:i≠x:=fun e=>hx (e ▸ hi)
      have ib:i≠b:=fun e=>hb (e ▸ hi)
      rw [erase_insert_comm_of_ne _ b i ib,erase_insert_comm_of_ne _ x i ix]
      apply revTest_congr
      intro L hL
      have P:=List.mem_permutations.mp hL
      have bb:b∈L:=P.mem_iff.mpr (mem_toList.mpr (by simp))
      have K:=revealed_ge_sure F hF c x b bx L bb
      simp only [if_neg ix,id_eq]
      rw [max_eq_right ((bounds i (hs hi)).trans K)]
    rw [W] at E
    linarith only [E]

#print axioms actualRecurrences
end
end HeterogeneousSure
end OrderValue
