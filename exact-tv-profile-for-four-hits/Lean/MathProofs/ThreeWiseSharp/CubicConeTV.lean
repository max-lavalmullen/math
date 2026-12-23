import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ThreeWiseStability
open scoped BigOperators
open Finset
noncomputable section

def centeredLoss (m t : ℝ) := (1/2-m)*t^2+t^3/3

theorem tangent_centered (m y μ : ℝ) (hm : m≤1/4) (hy : -m≤y) (hμ : -m≤μ) :
    centeredLoss m μ+((1-2*m)*μ+μ^2)*(y-μ)≤centeredLoss m y := by
  have h : 0≤(y-μ)^2*((1/2-m)+(y+2*μ)/3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  unfold centeredLoss
  nlinarith only [h]

theorem group_centered (m : ℝ) (hm : m≤1/4) (y : Fin 4→ℝ) (U : Finset (Fin 4))
    (hy : ∀ i,-m≤y i) (hn : 0<U.card) :
    (U.card:ℝ)*centeredLoss m ((∑ i∈U,y i)/(U.card:ℝ))≤∑ i∈U,centeredLoss m (y i) := by
  let k : ℝ := U.card
  let s := ∑ i∈U,y i
  let μ := s/k
  have hk : 0<k := by dsimp [k]; exact_mod_cast hn
  have hs : (-m)*k≤s := by
    have h := sum_le_sum (fun i (_ : i∈U)=>hy i)
    simpa [s,k,sum_const,nsmul_eq_mul,mul_comm] using h
  have hμ : -m≤μ := (le_div_iff₀ hk).mpr hs
  have ht := sum_le_sum (fun i (_ : i∈U)=>tangent_centered m (y i) μ hm (hy i) hμ)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
  change _ * centeredLoss m μ+((1-2*m)*μ+μ^2)*(s-k*μ)≤_ at ht
  have he : k*μ=s := by dsimp [μ]; rw [mul_comm,div_mul_cancel₀ _ hk.ne']
  rw [he,sub_self,mul_zero,add_zero] at ht
  exact ht

theorem centeredLoss_pos (m t : ℝ) (hm : m≤1/4) (ht : -m≤t) : 0≤centeredLoss m t := by
  -- The nonnegative slope bound also follows directly from t ≥ -m, without assuming m≥0.
  have h : 0≤t^2*(1/2-m+t/3) := mul_nonneg (sq_nonneg _) (by linarith)
  unfold centeredLoss
  nlinarith only [h]

theorem cubic_balanced_L1 (m : ℝ) (hm : m≤1/4) (y : Fin 4→ℝ)
    (hy : ∀ i,-m≤y i) (hs : ∑ i,y i=0) :
    ((∑ i,|y i|)/2)^2/4 ≤ ∑ i,centeredLoss m (y i) := by
  classical
  let P := (univ : Finset (Fin 4)).filter (fun i=>0≤y i)
  let N := (univ : Finset (Fin 4)).filter (fun i=>¬(0≤y i))
  let L := ∑ i∈P,y i
  have hL : 0≤L := sum_nonneg (fun i hi=>(mem_filter.mp hi).2)
  have hN : (∑ i∈N,y i)=-L := by
    have H := sum_filter_add_sum_filter_not (s:=univ) (p:=fun i : Fin 4=>0≤y i) (f:=y)
    change L+(∑ i∈N,y i)=∑ i,y i at H
    linarith only [H,hs]
  have hcard : P.card+N.card=4 := by
    have H := sum_filter_add_sum_filter_not (s:=(univ : Finset (Fin 4)))
      (p:=fun i=>0≤y i) (f:=fun _ : Fin 4 => (1:ℕ))
    simpa [P,N] using H
  have hsplit : (∑ i∈P,centeredLoss m (y i))+(∑ i∈N,centeredLoss m (y i))=
      ∑ i,centeredLoss m (y i) :=
    sum_filter_add_sum_filter_not (s:=univ) (p:=fun i : Fin 4=>0≤y i) (f:=fun i=>centeredLoss m (y i))
  have hAbs : (∑ i,|y i|)/2=L := by
    have HA := sum_filter_add_sum_filter_not (s:=univ) (p:=fun i : Fin 4=>0≤y i) (f:=fun i=>|y i|)
    change (∑ i∈P,|y i|)+(∑ i∈N,|y i|)=∑ i,|y i| at HA
    have hp : (∑ i∈P,|y i|)=L :=
      sum_congr rfl (fun i hi=>abs_of_nonneg (mem_filter.mp hi).2)
    have hn : (∑ i∈N,|y i|)=L := by
      calc
        _ = ∑ i∈N,-y i := sum_congr rfl (fun i hi=>abs_of_nonpos (le_of_not_ge (mem_filter.mp hi).2))
        _ = L := by rw [sum_neg_distrib,hN,neg_neg]
    linarith only [HA,hp,hn]
  rw [hAbs,←hsplit]
  by_cases hz : L=0
  · rw [hz]
    exact le_trans (by norm_num : (0:ℝ)^2/4≤0)
      (add_nonneg (sum_nonneg (fun i _=>centeredLoss_pos m (y i) hm (hy i)))
        (sum_nonneg (fun i _=>centeredLoss_pos m (y i) hm (hy i))))
  have hp0 : 0<P.card := by
    by_contra! H
    have he : P=∅ := card_eq_zero.mp (by omega)
    exact hz (by simp [L,he])
  have hn0 : 0<N.card := by
    by_contra! H
    have he : N=∅ := card_eq_zero.mp (by omega)
    exact hz (by simpa [he] using hN.symm)
  have HP := group_centered m hm y P hy hp0
  have HN := group_centered m hm y N hy hn0
  change (P.card:ℝ)*centeredLoss m (L/(P.card:ℝ))≤_ at HP
  rw [hN] at HN
  have hNcap : (-m)*(N.card:ℝ)≤ -L := by
    have h := sum_le_sum (fun i (_ : i∈N)=>hy i)
    simpa [sum_const,nsmul_eq_mul,mul_comm,hN] using h
  have hM := mul_nonneg (show 0≤1/4-m by linarith) (sq_nonneg L)
  simp only [centeredLoss]
  rcases (show P.card=1 ∨ P.card=2 ∨ P.card=3 by omega) with hP | hP | hP
  · have hNC : N.card=3 := by omega
    norm_num [centeredLoss,hP] at HP
    norm_num [centeredLoss,hNC] at HN
    nlinarith only [HP,HN,hM,pow_nonneg hL 3,sq_nonneg L]
  · have hNC : N.card=2 := by omega
    norm_num [centeredLoss,hP] at HP
    norm_num [centeredLoss,hNC] at HN
    nlinarith only [HP,HN,hM]
  · have hNC : N.card=1 := by omega
    norm_num [centeredLoss,hP] at HP
    norm_num [centeredLoss,hNC] at HN
    norm_num [hNC] at hNcap
    have hNeg := mul_nonneg (show 0≤1/4-L by linarith only [hNcap,hm]) (sq_nonneg L)
    nlinarith only [HP,HN,hM,hNeg,sq_nonneg L]

#print axioms group_centered
#print axioms cubic_balanced_L1
end
end ThreeWiseStability
