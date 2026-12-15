import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace EvenTVBalance
open scoped BigOperators
open Finset
noncomputable section

variable {I : Type*} [DecidableEq I]

theorem products_two_small (A : Finset I) (hcard : 2≤A.card) (x : I→ℝ)
    (hx : ∀ i∈A,0≤x i ∧ x i≤1) (hs : (∑ i∈A,x i)≤1) :
    (∏ i∈A,x i) ≤ ∏ i∈A,(1-x i) := by
  by_cases hsmall : ∀ i∈A,x i≤1/2
  · exact prod_le_prod (fun i hi=>(hx i hi).1) (fun i hi=>by linarith only [hsmall i hi])
  · push_neg at hsmall
    obtain ⟨i,hi,hbig⟩:=hsmall
    obtain ⟨j,hj,hji⟩:=A.exists_ne_of_one_lt_card (by omega) i
    have hpair (k : I) (hk : k∈A) (hki : k≠i) : x i+x k≤1 := by
      have hsub : ({i,k} : Finset I)⊆A := by
        intro l hl
        simp only [mem_insert,mem_singleton] at hl
        rcases hl with rfl|rfl <;> assumption
      have h := sum_le_sum_of_subset_of_nonneg hsub (fun l hl _=>(hx l hl).1)
      rw [sum_insert (by simpa [eq_comm] using hki),sum_singleton] at h
      exact h.trans hs
    let B := (A.erase i).erase j
    have hB : ∀ k∈B, 0≤x k ∧ x k≤1/2 := by
      intro k hk
      have h := mem_erase.mp (mem_erase.mp hk).2
      refine ⟨(hx k h.2).1,?_⟩
      linarith only [hpair k h.2 h.1,hbig]
    have hprod : (∏ k∈B,x k) ≤ ∏ k∈B,(1-x k) := prod_le_prod (fun k hk=>(hB k hk).1) (fun k hk=>by linarith only [(hB k hk).2])
    have hpairprod : x j*x i≤(1-x j)*(1-x i) := by nlinarith only [hpair j hj hji]
    rw [←prod_erase_mul _ _ hi,←prod_erase_mul _ _ (mem_erase.mpr ⟨hji,hj⟩),
        ←prod_erase_mul A (fun a=>1-x a) hi,
        ←prod_erase_mul (A.erase i) (fun a=>1-x a) (mem_erase.mpr ⟨hji,hj⟩)]
    change (∏ k∈B,x k)*x j*x i≤(∏ k∈B,(1-x k))*(1-x j)*(1-x i)
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul hprod hpairprod (mul_nonneg (hx j hj).1 (hx i hi).1)
      (prod_nonneg (fun k hk=>by linarith only [(hB k hk).2]))

theorem fixed_pair_balance (P Q a b c d : ℝ) (hPQ : P≤Q) (hS : a+b=c+d)
    (hu : a*b≤c*d) :
    1-Q*(1-c)*(1-d)+P*c*d ≤ 1-Q*(1-a)*(1-b)+P*a*b := by
  have e : (1-Q*(1-c)*(1-d)+P*c*d)-(1-Q*(1-a)*(1-b)+P*a*b)=
      (P-Q)*(c*d-a*b) := by
    have h := congrArg (fun u : ℝ => Q*u) hS
    nlinarith only [h]
  apply sub_nonpos.mp
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hPQ) (sub_nonneg.mpr hu)

theorem pair_transfer (a b t : ℝ) (ht : 0≤t) (h : t≤b-a) : a*b≤(a+t)*(b-t) := by
  nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)]


def fullScore (A : Finset I) (x : I→ℝ) : ℝ :=
  1-(∏ i∈A,(1-x i))+(∏ i∈A,x i)

theorem replace_pair_lower (B : Finset I) (hcard : 2≤B.card)
    (i j : I) (hi : i∉B) (hj : j∉B) (hij : i≠j)
    (x y : I→ℝ) (hbox : ∀ k∈B,0≤x k ∧ x k≤1) (hs : (∑ k∈B,x k)≤1)
    (hrest : ∀ k∈B,y k=x k) (hS : x i+x j=y i+y j)
    (hp : x i*x j≤y i*y j) :
    fullScore (insert i (insert j B)) y ≤ fullScore (insert i (insert j B)) x := by
  have hni : i∉insert j B := by simp [hij,hi]
  have hx : (∏ k∈B,y k)=∏ k∈B,x k := prod_congr rfl hrest
  have hc : (∏ k∈B,(1-y k))=∏ k∈B,(1-x k) :=
    prod_congr rfl fun k hk => by rw [hrest k hk]
  unfold fullScore
  rw [prod_insert hni,prod_insert hj,prod_insert hni,prod_insert hj,
    prod_insert hni,prod_insert hj,prod_insert hni,prod_insert hj,hx,hc]
  have h := fixed_pair_balance (∏ k∈B,x k) (∏ k∈B,(1-x k))
    (x i) (x j) (y i) (y j) (products_two_small B hcard x hbox hs) hS hp
  convert h using 1 <;> ring


def changedPair (x : I→ℝ) (i j : I) (t : ℝ) : I→ℝ :=
  fun k => if k=i then x k+t else if k=j then x k-t else x k

theorem insert_erase_pair {A : Finset I} {i j : I} (hi : i∈A) (hj : j∈A) (hij : i≠j) :
    insert i (insert j ((A.erase i).erase j))=A := by
  rw [insert_erase (mem_erase.mpr ⟨Ne.symm hij,hj⟩),insert_erase hi]

theorem sum_changedPair (A : Finset I) (x : I→ℝ) (i j : I) (t : ℝ)
    (hi : i∈A) (hj : j∈A) (hij : i≠j) :
    (∑ k∈A,changedPair x i j t k)=∑ k∈A,x k := by
  let B := (A.erase i).erase j
  have hn₀ : j∉B := by simp [B]
  have hn₁ : i∉insert j B := by simp [B,hij]
  rw [←insert_erase_pair hi hj hij]
  rw [sum_insert hn₁,sum_insert hn₀,sum_insert hn₁,sum_insert hn₀]
  have eq : (∑ k∈B,changedPair x i j t k)=∑ k∈B,x k := by
    apply sum_congr rfl
    intro k hk
    have hh := mem_erase.mp hk
    simp [changedPair,hh.1,(mem_erase.mp hh.2).1]
  rw [eq]
  simp [changedPair,hij,Ne.symm hij]
  ring

theorem there_are_both_sides (A : Finset I) (x : I→ℝ) (m : ℝ)
    (h : (∑ i∈A,x i)=(A.card:ℝ)*m) (hne : ∃ i∈A,x i≠m) :
    (∃ i∈A,x i<m) ∧ ∃ j∈A,m<x j := by
  obtain ⟨k,hk,hkm⟩:=hne
  have hm : (∑ i∈A,m)=(A.card:ℝ)*m := by simp [sum_const,nsmul_eq_mul]
  constructor
  · by_contra! hn
    have hlt := sum_lt_sum (fun i hi=>hn i hi)
      ⟨k,hk,lt_of_le_of_ne (hn k hk) (Ne.symm hkm)⟩
    linarith only [h,hm,hlt]
  · by_contra! hn
    have hlt := sum_lt_sum (fun i hi=>hn i hi)
      ⟨k,hk,lt_of_le_of_ne (hn k hk) hkm⟩
    linarith only [h,hm,hlt]

variable [Fintype I]
def constantOn (A : Finset I) (m : ℝ) (x : I→ℝ) : I→ℝ :=
  fun i => if i∈A then m else x i

theorem group_average_score (hcard : 4≤Fintype.card I) (A : Finset I) (m : ℝ) :
    ∀ (x : I→ℝ), (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)≤1 →
      (∑ i∈A,x i)=(A.card:ℝ)*m →
      fullScore univ (constantOn A m x) ≤ fullScore univ x := by
  let bad (x : I→ℝ) := A.filter (fun i=>x i≠m)
  suffices aux : ∀ (n : ℕ) (x : I→ℝ), (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)≤1 →
      (∑ i∈A,x i)=(A.card:ℝ)*m → (bad x).card=n →
      fullScore univ (constantOn A m x) ≤ fullScore univ x by
    intro x hx hs hm
    exact aux (bad x).card x hx hs hm rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n IH =>
    intro x hx hs hm hn
    by_cases hex : ∃ i∈A,x i≠m
    · obtain ⟨⟨i,hi,hlo⟩,⟨j,hj,hhi⟩⟩ := there_are_both_sides A x m hm hex
      have hij : i≠j := by intro h; subst j; linarith only [hlo,hhi]
      let t := min (m-x i) (x j-m)
      let y := changedPair x i j t
      have ht : 0<t := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
      have ht₁ : t≤m-x i := min_le_left _ _
      have ht₂ : t≤x j-m := min_le_right _ _
      have ym : y i=x i+t ∧ y j=x j-t := by simp [y,changedPair,hij,Ne.symm hij]
      have yr : ∀ k,k≠i→k≠j→y k=x k := by intro k hki hkj; simp [y,changedPair,hki,hkj]
      have hy : ∀ k,0≤y k ∧ y k≤1 := by
        intro k
        by_cases hki:k=i
        · subst k
          rw [ym.1]
          constructor <;> linarith only [(hx i).1,(hx j).2,ht,ht₁,hhi]
        by_cases hkj:k=j
        · subst k
          rw [ym.2]
          constructor <;> linarith only [(hx i).1,(hx j).2,ht,ht₂,hlo]
        rw [yr k hki hkj]; exact hx k
      have hys : (∑ k,y k)≤1 := by
        dsimp [y]; rw [sum_changedPair univ x i j t (mem_univ _) (mem_univ _) hij]
        exact hs
      have hym : (∑ k∈A,y k)=(A.card:ℝ)*m := by
        dsimp [y]; rwa [sum_changedPair A x i j t hi hj hij]
      have hsub : bad y⊆bad x := by
        intro k hk
        have H := mem_filter.mp hk
        apply mem_filter.mpr
        refine ⟨H.1,?_⟩
        by_cases hki:k=i
        · subst k; exact ne_of_lt hlo
        by_cases hkj:k=j
        · subst k; exact ne_of_gt hhi
        rw [←yr k hki hkj]; exact H.2
      have hneq : bad y≠bad x := by
        intro h
        have hmid : y i=m ∨ y j=m := by
          rcases le_total (m-x i) (x j-m) with h₁ | h₂
          · left; rw [ym.1,show t=m-x i from min_eq_left h₁]; ring
          · right; rw [ym.2,show t=x j-m from min_eq_right h₂]; ring
        rcases hmid with e|e
        · have H : i∈bad x := mem_filter.mpr ⟨hi,ne_of_lt hlo⟩
          have K : _∈bad y := h.symm ▸ H
          exact (mem_filter.mp K).2 e
        · have H : j∈bad x := mem_filter.mpr ⟨hj,ne_of_gt hhi⟩
          have K : _∈bad y := h.symm ▸ H
          exact (mem_filter.mp K).2 e
      have hlt : (bad y).card<n := by
        rw [←hn]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩)
      have H := IH (bad y).card hlt y hy hys hym rfl
      have he : constantOn A m x=constantOn A m y := by
        funext k
        by_cases hk:k∈A
        · simp [constantOn,hk]
        have hki : k≠i := fun e=>hk (e.symm ▸ hi)
        have hkj : k≠j := fun e=>hk (e.symm ▸ hj)
        simp [constantOn,hk,yr k hki hkj]
      rw [←he] at H
      apply H.trans
      let B := ((univ : Finset I).erase i).erase j
      have hB : B.card≥2 := by
        dsimp [B]
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩),
          card_erase_of_mem (mem_univ i),Finset.card_univ]
        omega
      have hBi : i∉B := by simp [B,hij]
      have hBj : j∉B := by simp [B]
      have hBs : (∑ k∈B,x k)≤1 :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun k _ _=>(hx k).1)).trans hs
      have hBr : ∀ k∈B,y k=x k := by
        intro k hk
        exact yr k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
      have hS : x i+x j=y i+y j := by rw [ym.1,ym.2]; ring
      have hp : x i*x j≤y i*y j := by
        rw [ym.1,ym.2]
        exact pair_transfer _ _ _ ht.le (by linarith only [ht₁,hhi])
      have H' := replace_pair_lower B hB i j hBi hBj hij x y (fun k _=>hx k) hBs hBr hS hp
      rwa [insert_erase_pair (mem_univ i) (mem_univ j) hij] at H'
    · have he : constantOn A m x=x := by
        funext i
        by_cases h : i∈A
        · have he' : x i=m := by
            by_contra! hh
            exact hex ⟨i,h,hh⟩
          simp [constantOn,h,he']
        · simp [constantOn,h]
      rw [he]

#print axioms replace_pair_lower
#print axioms group_average_score
end
end EvenTVBalance
