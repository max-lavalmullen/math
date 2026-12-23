import MathProofs.OrderValueManySure.ManySureRecurrence
import MathProofs.OrderValueHorizonPanels
namespace ManySure
open OrderValue Finset
open scoped BigOperators
noncomputable section

def sure (t : ℝ) : ℝ := max 1 t
def maps {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (i : Fin n) : ℝ→ℝ :=
  if i=a then A else if i=b then B else sure

theorem solo_ge (A : ℝ→ℝ) (h0 : A 0=1) (h1 : 1≤A 1) (m : ℕ) :
    1≤soloActual A m := by
  rw [solo_formula A h0]
  have H : 0≤(m:ℝ)*(A 1-1)/((m:ℝ)+1) := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1)) (by positivity)
  linarith

theorem pair_ge (A B : ℝ→ℝ) (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) (m : ℕ) :
    1≤pairActual A B m := by
  induction m with
  | zero => unfold pairActual; linarith [hA (B 0),hB (A 0)]
  | succ m ih =>
    rw [pairActual,le_div_iff₀ (by positivity)]
    nlinarith [hA (soloActual B (m+1)),hB (soloActual A (m+1)),
      mul_nonneg (show 0≤(m:ℝ)+1 by positivity) (sub_nonneg.mpr ih)]

theorem no_special {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (m : ℕ)
    (S : Finset (Fin n)) (hc : S.card=m+1) (ha : a∉S) (hb : b∉S) :
    hiddenStage (maps a b A B) (m+1) S=1 := by
  induction m generalizing S with
  | zero =>
    rw [hiddenStage]
    have H : ∀ i∈S, maps a b A B i (hiddenStage (maps a b A B) 0 (S.erase i))=1 := by
      intro i hi
      have ia : i≠a := fun e=>ha (e ▸ hi)
      have ib : i≠b := fun e=>hb (e ▸ hi)
      simp [maps,ia,ib,sure,hiddenStage]
    rw [sum_congr rfl H,sum_const,nsmul_eq_mul,mul_one]; simp [hc]
  | succ m ih =>
    rw [hiddenStage]
    have H : ∀ i∈S, maps a b A B i (hiddenStage (maps a b A B) (m+1) (S.erase i))=1 := by
      intro i hi
      have ia : i≠a := fun e=>ha (e ▸ hi)
      have ib : i≠b := fun e=>hb (e ▸ hi)
      have he : (S.erase i).card=m+1 := by rw [card_erase_of_mem hi,hc]; omega
      rw [ih (S.erase i) he (fun h=>ha (mem_of_mem_erase h)) (fun h=>hb (mem_of_mem_erase h))]
      simp [maps,ia,ib,sure]
    rw [sum_congr rfl H,sum_const,nsmul_eq_mul,mul_one]
    rw [div_self]
    rw [hc]
    positivity

-- Only a is present; b is excluded. Exactly m sure labels remain.
theorem one_special {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ)
    (hab : a≠b) (h0 : A 0=1) (h1 : 1≤A 1) (m : ℕ)
    (S : Finset (Fin n)) (hc : S.card=m+1) (ha : a∈S) (hb : b∉S) :
    hiddenStage (maps a b A B) (m+1) S=soloActual A m := by
  induction m generalizing S with
  | zero =>
    have E : S={a} := eq_singleton_iff_unique_mem.2 ⟨ha,fun i hi=>by
      have H : ({a}:Finset (Fin n))⊆S := singleton_subset_iff.2 ha
      have F := eq_of_subset_of_card_le H (by simpa using hc.le)
      simpa [←F] using hi⟩
    rw [E]
    simp [hiddenStage,maps,soloActual]
  | succ m ih =>
    rw [hiddenStage,soloActual]
    let f := fun i=>maps a b A B i (hiddenStage (maps a b A B) (m+1) (S.erase i))
    have hac : (S.erase a).card=m+1 := by rw [card_erase_of_mem ha,hc]; omega
    have hfa : f a=A 1 := by
      dsimp [f]
      rw [no_special a b A B m (S.erase a) hac (not_mem_erase _ _) (fun h=>hb (mem_of_mem_erase h))]
      simp [maps]
    have hrest : ∀ i∈S.erase a, f i=soloActual A m := by
      intro i hi
      obtain ⟨ia,hi⟩ := mem_erase.1 hi
      have ib : i≠b := fun e=>hb (e ▸ hi)
      have he : (S.erase i).card=m+1 := by rw [card_erase_of_mem hi,hc]; omega
      dsimp [f]
      rw [ih (S.erase i) he (mem_erase.2 ⟨Ne.symm ia,ha⟩) (fun h=>hb (mem_of_mem_erase h))]
      simp [maps,ia,ib,sure,max_eq_right (solo_ge A h0 h1 m)]
    change (∑ i∈S,f i)/(S.card:ℝ)=_
    rw [←sum_erase_add _ _ ha,sum_congr rfl hrest,sum_const,nsmul_eq_mul,hfa,hac,hc]
    push_cast
    ring

theorem maps_swap {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (hab : a≠b) :
    maps a b A B=maps b a B A := by
  funext i
  by_cases ia : i=a
  · subst i; simp [maps,hab]
  · by_cases ib : i=b
    · simp [maps,ia,ib,Ne.symm hab]
    · simp [maps,ia,ib,Ne.symm hab]

theorem two_special {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ)
    (hab : a≠b) (hA0 : A 0=1) (hB0 : B 0=1)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) (m : ℕ)
    (S : Finset (Fin n)) (hc : S.card=m+2) (ha : a∈S) (hb : b∈S) :
    hiddenStage (maps a b A B) (m+2) S=pairActual A B m := by
  induction m generalizing S with
  | zero =>
    have E : S={a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl; exact ha; exact hb
      · simp [hc,hab]
    rw [E]
    simp [hiddenStage,maps,hab,Ne.symm hab,pairActual]
  | succ m ih =>
    rw [hiddenStage,pairActual]
    let f := fun i=>maps a b A B i (hiddenStage (maps a b A B) (m+2) (S.erase i))
    have hac : (S.erase a).card=(m+1)+1 := by rw [card_erase_of_mem ha,hc]; omega
    have hbc : (S.erase b).card=(m+1)+1 := by rw [card_erase_of_mem hb,hc]; omega
    have hfa : f a=A (soloActual B (m+1)) := by
      dsimp [f]
      have HE := one_special b a B A (Ne.symm hab) hB0 (hB 1) (m+1)
        (S.erase a) hac (mem_erase.2 ⟨Ne.symm hab,hb⟩) (not_mem_erase _ _)
      rw [←maps_swap a b A B hab] at HE
      rw [HE]
      simp [maps]
    have hfb : f b=B (soloActual A (m+1)) := by
      dsimp [f]
      rw [one_special a b A B hab hA0 (hA 1) (m+1)
        (S.erase b) hbc (mem_erase.2 ⟨hab,ha⟩) (not_mem_erase _ _)]
      simp [maps,Ne.symm hab]
    have hba : b∈S.erase a := mem_erase.2 ⟨Ne.symm hab,hb⟩
    have hrest : ∀ i∈(S.erase a).erase b, f i=pairActual A B m := by
      intro i hi
      obtain ⟨ib,hia⟩ := mem_erase.1 hi
      obtain ⟨ia,hi⟩ := mem_erase.1 hia
      have he : (S.erase i).card=m+2 := by rw [card_erase_of_mem hi,hc]; omega
      dsimp [f]
      rw [ih (S.erase i) he (mem_erase.2 ⟨Ne.symm ia,ha⟩) (mem_erase.2 ⟨Ne.symm ib,hb⟩)]
      simp [maps,ia,ib,sure,max_eq_right (pair_ge A B hA hB m)]
    have Hcc : ((S.erase a).erase b).card=m+1 := by rw [card_erase_of_mem hba,hac]; omega
    change (∑ i∈S,f i)/(S.card:ℝ)=_
    rw [←sum_erase_add _ _ ha,←sum_erase_add _ _ hba,sum_congr rfl hrest,
      sum_const,nsmul_eq_mul,hfa,hfb,Hcc,hc]
    push_cast
    ring

theorem actual_hidden_formula (m : ℕ) (a b : Fin (m+2)) (A B : ℝ→ℝ)
    (hab : a≠b) (hA0 : A 0=1) (hB0 : B 0=1)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) :
    hiddenOrder (maps a b A B)=hidden m A B (A 1-1) (B 1-1) := by
  unfold hiddenOrder
  rw [two_special a b A B hab hA0 hB0 hA hB m _ (by simp) (mem_univ _) (mem_univ _),
    pair_formula A B hA0 hB0]

#print axioms two_special
#print axioms actual_hidden_formula
#print axioms no_special
#print axioms one_special
end
end ManySure
