import MathProofs.DecisionStoppingErasedLoss
import MathProofs.DecisionStoppingErasedLowWeights
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m : ℕ}

/-- Among sets of at most m indices a nonnegative nonincreasing sequence
has largest mass on the first m indices. Exact exchange certificate. -/
theorem prefix_dominates (q : Fin (n+1)→ℝ) (QN : ∀ k,0 ≤ q k) (Q : Antitone q)
    (H : m ≤ n) (S : Finset (Fin (n+1))) (G : S.card ≤ m) :
    ∑ k∈S,q k≤∑ k∈prefixSet (n+1) m,q k := by
  classical
  let T := prefixSet (n+1) m
  let j : Fin (n+1) := ⟨m,by omega⟩
  have TC : T.card=m := prefixSet_card _ _ (by omega)
  have A : (S\T).card≤(T\S).card := card_sdiff_le_card_sdiff_iff.mpr (by omega)
  have L (k : Fin (n+1)) (h : k∈S\T) : q k≤q j := by
    have X : ¬k.val < m := fun e=>(mem_sdiff.mp h).2 (by simp [T,prefixSet,e])
    apply Q;change m ≤ k.val;omega
  have U (k : Fin (n+1)) (h : k∈T\S) : q j≤q k := by
    have X : k.val < m := (mem_filter.mp (mem_sdiff.mp h).1).2
    apply Q;change k.val ≤ m;omega
  have B : ∑ k∈S\T,q k≤∑ k∈T\S,q k := by
    calc
      _ ≤ ∑ _k∈S\T,q j := sum_le_sum L
      _ ≤ ∑ _k∈T\S,q j := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast A) (QN j)
      _ ≤ _ := sum_le_sum U
  have E1 : (∑ k∈S\T,q k)+(∑ k∈S∩T,q k)=∑ k∈S,q k := by
    have E : S\T=S\(S∩T) := by ext k;simp
    rw [E]
    exact sum_sdiff inter_subset_left
  have E2 : (∑ k∈T\S,q k)+(∑ k∈S∩T,q k)=∑ k∈T,q k := by
    rw [inter_comm S T]
    have E : T\S=T\(T∩S) := by ext k;simp
    rw [E]
    exact sum_sdiff inter_subset_left
  linarith

theorem pure_book_prefix_gain (r h : ℝ) (R : 1 ≤ r)
    (q : Fin (n+1)→ℝ) (QN : ∀ k,0 ≤ q k) (QS : ∑ k,q k=1) (Q : Antitone q)
    (MN : m ≤ n) (QH : ∀ l,q l-(r-1)*tailMass q l≤h)
    (e : Fin (n+1)→Fin (m+1)) (d : Fin (m+1)→Fin (n+1)) :
    1-((∑ k∈prefixSet (n+1) m,q k)+h) ≤ ∑ k,q k*feeGame r 1 (d (e k)) k := by
  classical
  let S:=pureBook d
  let l:=bookLast d
  have hl : l∈S := bookLast_in d
  have T (k : Fin (n+1)) :
      feeGame r 1 (d (bestBookEncode d k)) k≤feeGame r 1 (d (e k)) k := by
    rw [bestBook_loss]
    change 1-(if k∈S then 1 else 0)+(r-1)*(if l < k then 1 else 0) ≤ _
    have hmax : d (e k) ≤ l := S.le_max' _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    by_cases H : l < k
    · have K : k∉S := fun hk=>(not_le_of_gt H) (S.le_max' k hk)
      have DL : d (e k)<k := hmax.trans_lt H
      simp [H,K,feeGame,DL]
    · by_cases K : k∈S
      · simp [H,K];exact feeGame_nonneg r 1 (by linarith) (by norm_num) _ _
      · have E : d (e k)≠k := fun E=>K (mem_image.mpr ⟨_,mem_univ _,E⟩)
        rcases lt_or_gt_of_ne E with L|L
        · simp [H,K,feeGame,L];exact R
        · simp [H,K,feeGame,not_lt.mpr L.le,L]
  have U : (∑ k∈S,q k) ≤ (∑ k∈prefixSet (n+1) m,q k)+q l := by
    have HS : (S.erase l).card ≤ m := by
      have V:=pureBook_card_le d;have E:=card_erase_of_mem hl;change S.card ≤ m+1 at V;omega
    rw [←sum_erase_add _ _ hl]
    exact add_le_add_right (prefix_dominates q QN Q MN (S.erase l) HS) _
  have W : 1-(∑ k∈S,q k)+(r-1)*tailMass q l =
      ∑ k,q k*feeGame r 1 (d (bestBookEncode d k)) k := by
    simp_rw [bestBook_loss,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,QS]
    have X : (∑ k : Fin (n+1),q k*(if k∈S then 1 else 0))=∑ k∈S,q k := by
      simp only [mul_ite,mul_one,mul_zero,←sum_filter];simp
    have Y (k : Fin (n+1)) : q k*((r-1)*(if l < k then 1 else 0))=(r-1)*(if l < k then q k else 0) := by
      split <;> simp <;> ring
    change _=1-(∑ k,q k*(if k∈S then 1 else 0))+(∑ k,q k*((r-1)*(if l < k then 1 else 0)))
    simp_rw [X,Y,←mul_sum,tailMass]
  have J := QH l
  calc
    _ ≤ 1-(∑ k∈S,q k)+(r-1)*tailMass q l := by linarith only [U,J]
    _ = _ := W
    _ ≤ _ := sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (T k) (QN k)

theorem noisy_prefix_dual {U : Type} [Fintype U] (r p h : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p ≤ 1)
    (q : Fin (n+1)→ℝ) (QN : ∀ k,0 ≤ q k) (QS : ∑ k,q k=1)
    (Q : Antitone q) (MN : m≤n) (QH : ∀ l,q l-(r-1)*tailMass q l≤h)
    (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ) (B : U→Fin (m+1)→ℝ)
    (D : U→Fin (m+1)→Fin (n+1)→ℝ)
    (PN : ∀ u,0 ≤ π u) (PS : ∑ u,π u=1)
    (EN : ∀ u k z,0 ≤ E u k z) (ES : ∀ u k,∑ z,E u k z=1)
    (BN : ∀ u z,0 ≤ B u z) (BS : ∀ u,∑ z,B u z=1)
    (DN : ∀ u z j,0 ≤ D u z j) (DS : ∀ u z,∑ j,D u z j=1) :
    ∃ k,1-(p*(∑ k∈prefixSet (n+1) m,q k)+h) ≤ ∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k := by
  classical
  let v := 1-(p*(∑ k∈prefixSet (n+1) m,q k)+h)
  have L (u : U) : v ≤ ∑ k,q k*noisyRisk r 1 p (E u) (B u) (D u) k := by
    obtain ⟨e,d,H⟩ := bayes_derandomize r 1 q QN (E u) (D u) (EN u) (ES u) (DN u) (DS u)
    have A := (pure_book_prefix_gain r h R q QN QS Q MN QH e d).trans H
    have Z := erased_prior_lower r h R q QS QH (B u) (D u) (BN u) (BS u) (DN u) (DS u)
    have T := add_le_add (mul_le_mul_of_nonneg_left A P) (mul_le_mul_of_nonneg_left Z (sub_nonneg.mpr PU))
    unfold noisyRisk
    calc
      v = p*(1-((∑ k∈prefixSet (n+1) m,q k)+h))+(1-p)*(1-h) := by unfold v;ring
      _ ≤ _ := T
      _ = _ := by simp_rw [mul_sum,mul_add,sum_add_distrib];congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring
  have T : v ≤ ∑ k,q k*(∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k) := by
    calc
      v=∑ u,π u*v := by rw [←sum_mul,PS,one_mul]
      _ ≤ ∑ u,π u*(∑ k,q k*noisyRisk r 1 p (E u) (B u) (D u) k) := sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (L u) (PN u)
      _ = _ := by simp_rw [mul_sum];rw [sum_comm];apply sum_congr rfl;intro k _;apply sum_congr rfl;intro u _;ring
  by_contra! X
  obtain ⟨k,hk⟩ : ∃ k,0 < q k := by
    by_contra! J;have W : ∑ k,q k≤0 := sum_nonpos fun k _=>J k
    linarith
  have W : (∑ k,q k*(∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k)) < ∑ k,q k*v := by
    apply sum_lt_sum
    · intro j _;exact mul_le_mul_of_nonneg_left (X j).le (QN j)
    · exact ⟨k,mem_univ _,mul_lt_mul_of_pos_left (X k) hk⟩
  rw [←sum_mul,QS,one_mul] at W
  exact (not_lt_of_ge T) W

#print axioms noisy_prefix_dual
#print axioms prefix_dominates
#print axioms pure_book_prefix_gain
end
end DecisionStoppingErasedAdvice
