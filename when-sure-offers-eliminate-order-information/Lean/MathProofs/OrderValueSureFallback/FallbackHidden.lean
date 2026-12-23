import MathProofs.OrderValueManySure.ManySurePermutation
namespace Fallback
open OrderValue ManySure Finset Filter Topology
noncomputable section

def hiddenSeeded {n : ℕ} (F : Fin n→ℝ→ℝ) (t : ℝ) : ℕ→Finset (Fin n)→ℝ
  | 0,_ => t
  | k+1,S => (∑ i∈S,F i (hiddenSeeded F t k (S.erase i)))/(S.card:ℝ)

theorem hidden_zero {n : ℕ} (F : Fin n→ℝ→ℝ) (k : ℕ) (S : Finset (Fin n)) :
    hiddenSeeded F 0 k S=hiddenStage F k S := by
  induction k generalizing S with
  | zero=>rfl
  | succ k ih=>simp [hiddenSeeded,hiddenStage,ih]

def stageOK {n : ℕ} (F : Fin n→ℝ→ℝ) :=
  ∀ i u v, u≤v → 0≤F i v-F i u ∧ F i v-F i u≤v-u

theorem seeded_hidden_ge {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : ∀ i t,1≤t→1≤F i t)
    (k : ℕ) (S : Finset (Fin n)) (hc:S.card=k) :
    1≤hiddenSeeded F 1 k S := by
  induction k generalizing S with
  | zero=>rfl
  | succ k ih=>
    rw [hiddenSeeded,le_div_iff₀ (by rw [hc];positivity),one_mul]
    have H : ∀ i∈S, (1:ℝ)≤F i (hiddenSeeded F 1 k (S.erase i)) := by
      intro i hi
      apply hF
      exact ih _ (by rw [card_erase_of_mem hi,hc];omega)
    simpa using sum_le_sum H

theorem hidden_monotone {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : stageOK F)
    (u v : ℝ) (huv : u≤v) (k : ℕ) (S : Finset (Fin n)) :
    hiddenSeeded F u k S≤hiddenSeeded F v k S := by
  induction k generalizing S with
  | zero=>exact huv
  | succ k ih=>
    rw [hiddenSeeded,hiddenSeeded]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i hi
    exact sub_nonneg.mp (hF i _ _ (ih _)).1

theorem sum_filter_erase {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α→Prop) [DecidablePred p] :
    (∑ i∈S,((S.erase i).filter p).card)= (S.card-1)*(S.filter p).card := by
  have E : ∀ i∈S, ((S.erase i).filter p).card=(S.filter p).card-(if p i then 1 else 0) := by
    intro i hi
    have H : (S.erase i).filter p=(S.filter p).erase i := by ext j;simp [and_left_comm,and_assoc]
    rw [H]
    by_cases h:p i
    · simp [h,card_erase_of_mem (mem_filter.mpr ⟨hi,h⟩)]
    · rw [erase_eq_of_not_mem (by simp [h]),if_neg h,Nat.sub_zero]
  have C : ∀ i∈S, ((S.erase i).filter p).card+(if p i then 1 else 0)=(S.filter p).card := by
    intro i hi
    rw [E i hi]
    by_cases h:p i
    · have hpos :0<(S.filter p).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
      simp only [if_pos h];omega
    · simp [h]
  have H := sum_congr rfl C
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at H
  have J : (∑ i∈S,if p i then 1 else 0)=(S.filter p).card := by
    rw [←sum_filter];simp
  rw [J] at H
  cases h:S.card with
  | zero=>have hs:=card_eq_zero.mp h;subst S;simp
  | succ k=>
    rw [h] at H
    change (∑ i∈S,((S.erase i).filter p).card)+(S.filter p).card=(k+1)*(S.filter p).card at H
    rw [Nat.add_mul,Nat.one_mul] at H
    simp only [Nat.succ_sub_one]
    omega

theorem hidden_fallback_bound {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : stageOK F)
    (p : Fin n→Prop) [DecidablePred p] (sureF : ∀ i,¬p i→F i=sure)
    (k : ℕ) (S : Finset (Fin n)) (hc:S.card=k+1) :
    0≤hiddenSeeded F 1 (k+1) S-hiddenSeeded F 0 (k+1) S ∧
    hiddenSeeded F 1 (k+1) S-hiddenSeeded F 0 (k+1) S≤((S.filter p).card:ℝ)/(S.card:ℝ) := by
  constructor
  · exact sub_nonneg.mpr (hidden_monotone F hF 0 1 (by norm_num) _ _)
  · induction k generalizing S with
    | zero=>
      rw [hiddenSeeded,hiddenSeeded,←sub_div]
      simp only [hiddenSeeded]
      have h : 0<(S.card:ℝ):=by rw [hc];positivity
      apply div_le_div_of_nonneg_right _ h.le
      rw [←sum_sub_distrib]
      have E : ∀ i∈S, F i 1-F i 0 ≤ (if p i then (1:ℝ) else 0) := by
        intro i hi
        by_cases H:p i
        · rw [if_pos H];exact (hF i 0 1 (by norm_num)).2.trans (by norm_num)
        · rw [if_neg H,sureF i H];norm_num [sure]
      apply (sum_le_sum E).trans_eq
      rw [←sum_filter];simp
    | succ k ih=>
      rw [hiddenSeeded,hiddenSeeded,←sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [←sum_sub_distrib]
      have E : ∀ i∈S, F i (hiddenSeeded F 1 (k+1) (S.erase i))-F i (hiddenSeeded F 0 (k+1) (S.erase i))
          ≤(((S.erase i).filter p).card:ℝ)/((k:ℝ)+1) := by
        intro i hi
        have J:=ih (S.erase i) (by rw [card_erase_of_mem hi,hc];omega)
        have K := (hF i _ _ (hidden_monotone F hF 0 1 (by norm_num) (k+1) (S.erase i))).2
        rw [show (S.erase i).card=k+1 by rw [card_erase_of_mem hi,hc];omega] at J
        exact K.trans (by simpa using J)
      apply (sum_le_sum E).trans_eq
      rw [←sum_div,←Nat.cast_sum,sum_filter_erase, hc]
      push_cast
      field_simp [show (k:ℝ)+1≠0 by positivity]
      <;> ring

#print axioms hidden_fallback_bound
end
end Fallback
