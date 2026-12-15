import MathProofs.ThreeWiseSharp.EvenTVLowerCount
import MathProofs.ThreeWiseSharp.EvenTVUpperCount
import MathProofs.ThreeWiseSharp.EvenUnionProfiles
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean

namespace EvenTVBalance
open scoped BigOperators
open Finset
open MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (expect hit)
noncomputable section

def profileCount (n : ℕ) (l : ℝ) : ℕ :=
  min (n/2) (Nat.floor ((n:ℝ)*(1-l)))

theorem branch_feasible_iff (n k : ℕ) (hn : 0<n) (hk : k≤n) (l : ℝ) :
    l≤((n-k:ℕ):ℝ)/(n:ℝ) ↔ (k:ℝ)≤(n:ℝ)*(1-l) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [le_div_iff₀ hnR,Nat.cast_sub hk]
  constructor <;> intro h <;> nlinarith only [h]

theorem profile_count_feasible (n : ℕ) (hn : 4≤n) (l : ℝ) (hf : l≤1-1/(n:ℝ)) :
    1≤profileCount n l ∧ profileCount n l<n ∧ l≤((n-profileCount n l:ℕ):ℝ)/n := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hF : (1:ℝ)≤(n:ℝ)*(1-l) := by
    have H := (branch_feasible_iff n 1 (by omega) (by omega) l).mp
    apply (show l≤((n-1:ℕ):ℝ)/n → 1≤(n:ℝ)*(1-l) from fun z => by simpa only [Nat.cast_one] using H z)
    rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one,sub_div,div_self hnR.ne']
    exact hf
  have hC1 : 1≤profileCount n l := le_min (by omega) (Nat.le_floor (by simpa using hF))
  have hC2 : profileCount n l<n := (min_le_left _ _).trans_lt (by omega)
  refine ⟨hC1,hC2,(branch_feasible_iff n _ (by omega) hC2.le l).mpr ?_⟩
  have H : ((profileCount n l:ℕ):ℝ)≤((Nat.floor ((n:ℝ)*(1-l)):ℕ):ℝ) := by
    exact_mod_cast (min_le_right (n/2) (Nat.floor ((n:ℝ)*(1-l))))
  exact H.trans (Nat.floor_le (by linarith))

theorem upper_count4 (l : ℝ) (hl : 0≤l) (hf : l≤1/4) :
    branchScore 4 2 l≤branchScore 4 3 l := by
  have he : branchScore 4 3 l-branchScore 4 2 l=l^2*(9-32*l)/108 := by
    norm_num [branchScore]
    ring
  rw [←sub_nonneg,he]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)

theorem profile_min (m k : ℕ) (hm : 2≤m) (hk₀ : 1≤k) (hk : k<2*m)
    (l : ℝ) (hl : 0≤l) (hf : l≤((2*m-k:ℕ):ℝ)/(2*m:ℕ))
    (hL : l≤1-1/((2*m:ℕ):ℝ)) :
    branchScore (2*m) (profileCount (2*m) l) l ≤ branchScore (2*m) k l := by
  let n := 2*m
  let q := profileCount n l
  have hn : 4≤n := by omega
  have ⟨hq₀,hq₁,hqF⟩ := profile_count_feasible n hn l hL
  have hHalf : n/2=m := by dsimp [n]; omega
  have hFloor : k≤Nat.floor ((n:ℝ)*(1-l)) :=
    Nat.le_floor ((branch_feasible_iff n k (by omega) hk.le l).mp hf)
  have hqm : q≤m := by unfold q profileCount; rw [hHalf]; exact min_le_left _ _
  by_cases hkm : k≤m
  · have hkq : k≤q := by unfold q profileCount; rw [hHalf]; exact le_min hkm hFloor
    exact lower_count_decreasing n k q hn hk₀ hkq (by omega) l hl hqF
  · have hq : q=m := by unfold q profileCount; rw [hHalf,min_eq_left]; omega
    change branchScore n q l≤branchScore n k l
    rw [hq]
    rcases eq_or_lt_of_le hm with h|h
    · have he : m=2 := h.symm
      have H : k=3 := by omega
      have hf4 : l≤(1/4:ℝ) := by simpa [he,H] using hf
      change branchScore (2*m) m l≤branchScore (2*m) k l
      rw [he,H]
      exact upper_count4 l hl hf4
    · have hm' : 3≤m := by omega
      exact higher_count_dominated m k hm' (by omega) hk l hl hf

theorem exact_profile_even (n : ℕ) (hn : 4≤n) (hen : Even n)
    (l : ℝ) (hl : 0≤l) (hL : l≤1-1/(n:ℝ)) :
    (∀ x : Fin n→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
      halfVariation n x=l → branchScore n (profileCount n l) l ≤ fullScore univ x) ∧
    (∃ x : Fin n→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧
       halfVariation n x=l ∧ fullScore univ x=branchScore n (profileCount n l) l) := by
  have ⟨hq₀,hq₁,hqF⟩ := profile_count_feasible n hn l hL
  refine ⟨?_,branch_attained n (profileCount n l) hn hq₀ hq₁ l hl hqF⟩
  intro x hx hs hv
  by_cases h : l=0
  · have H := funext (zero_variation_uniform n x (hv.trans h))
    have E : profileCount n l+(n-profileCount n l)=n := by omega
    rw [H]
    simp only [branchScore,fullScore,prod_const,card_univ,Fintype.card_fin]
    simp only [h,zero_div,add_zero,sub_zero,←pow_add]
    have hE : profileCount n 0+(n-profileCount n 0)=n := by simpa only [h] using E
    rw [hE]
  · have hpos : 0<halfVariation n x := by rw [hv]; exact lt_of_le_of_ne hl (Ne.symm h)
    obtain ⟨k,hk0,hk1,hf,H⟩ := branch_count_exists n hn x hx hs hpos
    rw [hv] at hf H
    obtain ⟨m,hm⟩ := hen
    have hnM : n=2*m := by omega
    have hm2 : 2≤m := by omega
    rw [hnM] at hf hk1 hL
    have hmin : branchScore n (profileCount n l) l ≤ branchScore n k l := by
      rw [hnM]
      exact profile_min m k hm2 hk0 hk1 l hl hf hL
    exact hmin.trans H

theorem exact_union_profile_even (n : ℕ) (hn : 4≤n) (hen : Even n)
    (l : ℝ) (hl : 0≤l) (hL : l≤1-1/(n:ℝ)) :
    (∀ x : Fin n→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
      halfVariation n x=l → ∃ q : Law (Fin n), IsAlmostIndependent x q ∧
      branchScore n (profileCount n l) l ≤ expect q (hit univ)) ∧
    (∃ x : Fin n→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧
       halfVariation n x=l ∧
       (∃ q : Law (Fin n), IsAlmostIndependent x q ∧
         expect q (hit univ)=branchScore n (profileCount n l) l) ∧
       ∀ q : Law (Fin n), IsAlmostIndependent x q →
         expect q (hit univ)≤branchScore n (profileCount n l) l) := by
  obtain ⟨hlo,⟨x,hx,hs,hv,he⟩⟩ := exact_profile_even n hn hen l hl hL
  refine ⟨?_,x,hx,hs,hv,?_⟩
  · intro y hy hsum htv
    obtain ⟨q,hq,hE,_⟩ := even_best_full_score n hn hen y hy hsum.le
    refine ⟨q,hq,?_⟩
    rw [hE]
    exact hlo y hy hsum htv
  · obtain ⟨q,hq,hE,hmax⟩ := even_best_full_score n hn hen x hx hs.le
    exact ⟨⟨q,hq,hE.trans he⟩,fun p hp=> (hmax p hp).trans_eq (hE.trans he)⟩

#print axioms profile_count_feasible
#print axioms profile_min
#print axioms exact_profile_even
#print axioms exact_union_profile_even
end
end EvenTVBalance
