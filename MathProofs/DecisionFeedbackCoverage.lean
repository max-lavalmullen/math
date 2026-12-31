import MathProofs.DecisionFeedbackSymmetry
import MathProofs.DecisionFeedbackBalance
namespace DecisionFeedback
open Finset
noncomputable section
variable {X Y B M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]

theorem context_sum_powerset (k:ℕ) (v : Finset X→ℕ) :
    (∑ H : Context X k,v H.val)=∑ H ∈ (univ : Finset X).powersetCard k,v H := by
  symm
  apply sum_subtype
  intro H
  simp [mem_powersetCard]

def fiber (c : X→Y) (y : Y) : Finset X := univ.filter (fun x=>c x=y)
def mono (c : X→Y) (H : Finset X) : ℕ :=
  if (H.image c).card≤1 then 1 else 0

theorem subset_fiber_iff (c : X→Y) (H : Finset X) (y : Y) :
    H⊆fiber c y ↔ ∀ x∈H,c x=y := by
  simp [fiber,Finset.subset_iff]

theorem mono_indicator (c : X→Y) (H : Finset X) (HN : H.Nonempty) :
    mono c H = ∑ y:Y,if H⊆fiber c y then 1 else 0 := by
  classical
  obtain ⟨x,hx⟩:=HN
  have Hc (y:Y) : H⊆fiber c y → c x=y := fun h=>(subset_fiber_iff c H y).mp h x hx
  rw [sum_eq_single (c x)]
  · unfold mono
    have iff : (H.image c).card≤1 ↔ H⊆fiber c (c x) := by
      constructor
      · intro h
        apply (subset_fiber_iff c H _).2
        intro a ha
        by_contra hn
        have hh : 1<(H.image c).card := one_lt_card.mpr ⟨c a,mem_image_of_mem _ ha,c x,mem_image_of_mem _ hx,hn⟩
        omega
      · intro h
        have sub : H.image c ⊆ {c x} := by
          apply image_subset_iff.mpr
          intro a ha
          simp [(subset_fiber_iff c H _).mp h a ha]
        simpa using card_le_card sub
    by_cases C : (H.image c).card≤1
    · rw [if_pos C,if_pos (iff.mp C)]
    · rw [if_neg C,if_neg (fun h=>C (iff.mpr h))]
  · intro b _ h
    rw [if_neg]
    exact fun hh=>h (Hc b hh).symm
  · simp

theorem mono_sum (c : X→Y) (k:ℕ) (K:0<k) :
    (∑ H : Context X k,mono c H.val)=∑ y,(fiberSize c y).choose k := by
  rw [context_sum_powerset]
  have h : (∑ H ∈ (univ : Finset X).powersetCard k,mono c H)=
      ∑ H ∈ (univ : Finset X).powersetCard k,∑ y:Y,if H⊆fiber c y then 1 else 0 := by
    apply sum_congr rfl
    intro H hH
    exact mono_indicator c H (card_pos.mp (by rw [(mem_powersetCard.mp hH).2];exact K))
  rw [h,sum_comm]
  apply sum_congr rfl;intro y _
  rw [←sum_filter]
  have E : ((univ : Finset X).powersetCard k).filter (fun H=>H⊆fiber c y)
      =(fiber c y).powersetCard k := by
    ext H
    simp [mem_powersetCard,and_comm]
  rw [E,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  rfl

theorem goodCount_add_mono (e : B→X→M) (H : Finset X) :
    goodCount e H+mono (label e) H=2 := by
  unfold goodCount mono
  split_ifs <;> omega

theorem goodCount_sum (e : B→X→M) (k : ℕ) (K:0<k) :
    (∑ H : Context X k,goodCount e H.val)+
      (∑ l:B→M,(fiberSize (label e) l).choose k)=2*(Fintype.card X).choose k := by
  rw [←mono_sum (label e) k K,←sum_add_distrib]
  simp_rw [goodCount_add_mono]
  rw [sum_const,card_univ,context_card,nsmul_eq_mul];simp [Nat.mul_comm]

def minMono (N L h : ℕ) : ℕ :=
  L*(N/L).choose (h+1)+(N%L)*(N/L).choose h

def exactValue (N L h : ℕ) : ℝ :=
  (2*(N.choose (h+1):ℝ)-minMono N L h)/
    ((N.choose (h+1):ℝ)*(h+1))

theorem pure_total_upper (p : Protocol X B M) (h:ℕ)
    (CAP : h+1≤2 ∨ Fintype.card M≤2) :
    (∑ H : Context X (h+1),(successes p H.val).card) +
      minMono (Fintype.card X) (Fintype.card (B→M)) h ≤
      2*(Fintype.card X).choose (h+1) := by
  have E:=goodCount_sum p.encoder (h+1) (by omega)
  have A : (∑ H:Context X (h+1),(successes p H.val).card)≤∑ H:Context X (h+1),goodCount p.encoder H.val := by
    apply sum_le_sum;intro H _
    exact capped_upper p H.val (card_pos.mp (by rw [H.prop];omega)) (by rw [H.prop];exact CAP)
  have L:=min_choose_sum (label p.encoder) h
  unfold minMono
  omega

theorem pure_total_attained (h:ℕ) (CAP : h+1≤2 ∨ Fintype.card M≤2) :
    ∃ p : Protocol X B M,
      (∑ H : Context X (h+1),(successes p H.val).card)+minMono (Fintype.card X) (Fintype.card (B→M)) h =
        2*(Fintype.card X).choose (h+1) := by
  obtain ⟨c,BAL⟩:=balanced_labels (X:=X) (Y:=B→M)
  let e : B→X→M:=fun b x=>c x b
  refine ⟨greedy e,?_⟩
  have E:=goodCount_sum e (h+1) (by omega)
  have A : (∑ H:Context X (h+1),(successes (greedy e) H.val).card)=
      ∑ H:Context X (h+1),goodCount e H.val := by
    apply sum_congr rfl;intro H _
    exact capped_count e H.val (card_pos.mp (by rw [H.prop];omega)) (by rw [H.prop];exact CAP)
  have L:=choose_sum_balanced c h BAL
  have EC : label e=c := rfl
  rw [EC,L] at E
  rw [A]
  exact E

theorem uniform_upper (p : Protocol X B M) (h:ℕ) (K:h+1≤Fintype.card X)
    (CAP : h+1≤2 ∨ Fintype.card M≤2) :
    uniformScore (k:=h+1) p ≤ exactValue (Fintype.card X) (Fintype.card (B→M)) h := by
  have A : (∑ H : Context X (h+1),((successes p H.val).card:ℝ)) +
    (minMono (Fintype.card X) (Fintype.card (B→M)) h:ℝ) ≤
    2*((Fintype.card X).choose (h+1):ℝ) := by exact_mod_cast pure_total_upper p h CAP
  unfold uniformScore exactValue
  rw [inc_sum_context,incidence_card]
  push_cast
  have P : 0<((Fintype.card X).choose (h+1):ℝ)*((h:ℝ)+1):=mul_pos (by exact_mod_cast Nat.choose_pos K) (by positivity)
  exact div_le_div_of_nonneg_right (by linarith) P.le

theorem uniform_attained (h:ℕ) (K:h+1≤Fintype.card X) (CAP : h+1≤2 ∨ Fintype.card M≤2) :
    ∃ p : Protocol X B M,uniformScore (k:=h+1) p=exactValue (Fintype.card X) (Fintype.card (B→M)) h := by
  obtain ⟨p,A⟩:=pure_total_attained (X:=X) (B:=B) (M:=M) h CAP
  refine ⟨p,?_⟩
  have A' : (∑ H : Context X (h+1),((successes p H.val).card:ℝ)) +
    (minMono (Fintype.card X) (Fintype.card (B→M)) h:ℝ) =
    2*((Fintype.card X).choose (h+1):ℝ) := by exact_mod_cast A
  unfold uniformScore exactValue
  rw [inc_sum_context,incidence_card]
  push_cast
  congr 1
  linarith

#print axioms mono_sum
#print axioms pure_total_upper
#print axioms pure_total_attained
#print axioms uniform_upper
#print axioms uniform_attained
end
end DecisionFeedback
