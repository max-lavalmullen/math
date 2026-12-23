import MathProofs.ThreeWiseSharp.EvenTVBalance
import MathProofs.ThreeWiseSharp.SixEightProfile

namespace EvenTVBalance
open scoped BigOperators
open Finset
noncomputable section

theorem sum_split {I : Type*} [DecidableEq I] [Fintype I] (P : Finset I) (a : I→ℝ) :
    (∑ i∈P,a i)+(∑ i∈univ\P,a i)=∑ i,a i := by
  rw [add_comm,sum_sdiff (subset_univ P)]

theorem split_average_score {I : Type*} [DecidableEq I] [Fintype I]
    (hcard : 4≤Fintype.card I) (P : Finset I) (u v : ℝ) (hu : 0≤u ∧ u≤1)
    (x : I→ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hs : (∑ i,x i)≤1)
    (hP : (∑ i∈P,x i)=(P.card:ℝ)*u)
    (hN : (∑ i∈univ\P,x i)=((univ\P : Finset I).card:ℝ)*v) :
    fullScore univ (fun i=>if i∈P then u else v)≤fullScore univ x := by
  let y := constantOn P u x
  let N := (univ : Finset I)\P
  have ha := group_average_score hcard P u x hx hs hP
  have hy : ∀ i,0≤y i ∧ y i≤1 := by
    intro i
    by_cases e : i∈P
    · simpa [y,constantOn,e] using hu
    · simpa [y,constantOn,e] using hx i
  have hYp : (∑ i∈P,y i)=∑ i∈P,x i := by
    rw [hP]
    rw [show (∑ i∈P,y i)=∑ i∈P,u from sum_congr rfl (fun i hi=>by simp [y,constantOn,hi])]
    simp [sum_const,nsmul_eq_mul]
  have hYn : (∑ i∈N,y i)=∑ i∈N,x i :=
    sum_congr rfl (fun i hi=>by simp [y,constantOn,(mem_sdiff.mp hi).2])
  have hyS : (∑ i,y i)≤1 := by
    rw [←sum_split P y,hYp,hYn,sum_split P x]
    exact hs
  have hb := group_average_score hcard N v y hy hyS (hYn.trans hN)
  have hc : constantOn N v y=(fun i=>if i∈P then u else v) := by
    funext i
    by_cases e : i∈P <;> simp [constantOn,y,N,e]
  rw [hc] at hb
  exact hb.trans ha

def halfVariation (n : ℕ) (x : Fin n→ℝ) : ℝ :=
  (∑ i,|x i-1/(n:ℝ)|)/2

theorem branch_count_exists (n : ℕ) (hn : 4≤n) (x : Fin n→ℝ)
    (hx : ∀ i,0≤x i ∧ x i≤1) (hs : (∑ i,x i)=1)
    (hL : 0<halfVariation n x) :
    ∃ k : ℕ, 1≤k ∧ k<n ∧ halfVariation n x≤((n-k:ℕ):ℝ)/n ∧
      branchScore n k (halfVariation n x)≤fullScore univ x := by
  classical
  let a := 1/(n:ℝ)
  let l := halfVariation n x
  let P := (univ : Finset (Fin n)).filter (fun i=>a≤x i)
  let N := (univ : Finset (Fin n))\P
  have hPN : P.card+N.card=n := by
    have h := card_sdiff_add_card_eq_card (subset_univ P)
    have hh : N.card+P.card=n := by simpa [N] using h
    omega
  have hna : (n:ℝ)*a=1 := by
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    dsimp [a]; rw [←mul_div_assoc,mul_one,div_self h]
  have hsum : (∑ i,(x i-a))=0 := by
    rw [sum_sub_distrib,hs,sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,hna,sub_self]
  have hLP : (∑ i∈P,(x i-a))=l := by
    have H := sum_split P (fun i=> x i-a)
    have K := sum_split P (fun i=>|x i-a|)
    have hp : (∑ i∈P,|x i-a|)=∑ i∈P,(x i-a) :=
      sum_congr rfl fun i hi=>abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hi).2)
    have hneg : ∀ i∈N,x i-a≤0 := by
      intro i hi
      have h : ¬a≤x i := by intro hh; exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
      exact sub_nonpos.mpr (le_of_not_ge h)
    have hN : (∑ i∈N,|x i-a|)= -(∑ i∈N,(x i-a)) := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun i hi=>abs_of_nonpos (hneg i hi)
    change (∑ i∈P,(x i-a))+(∑ i∈N,(x i-a))=∑ i,(x i-a) at H
    change (∑ i∈P,|x i-a|)+(∑ i∈N,|x i-a|)=∑ i,|x i-a| at K
    change (∑ i∈P,(x i-a))=(∑ i,|x i-a|)/2
    linarith only [H,K,hp,hN,hsum]
  have hLN : (∑ i∈N,(x i-a))=-l := by
    have H := sum_split P (fun i=>x i-a)
    change (∑ i∈P,(x i-a))+(∑ i∈N,(x i-a))=∑ i,(x i-a) at H
    linarith only [H,hLP,hsum]
  have hP0 : 0<P.card := by
    by_contra! H
    have e : P=∅ := card_eq_zero.mp (by omega)
    have hh : l=0 := by simpa [e] using hLP.symm
    exact (ne_of_gt hL) hh
  have hN0 : 0<N.card := by
    by_contra! H
    have e : N=∅ := card_eq_zero.mp (by omega)
    have hh : l=0 := by simpa [e] using hLN.symm
    exact (ne_of_gt hL) hh
  have hPk : 0<(P.card:ℝ) := by exact_mod_cast hP0
  have hNk : 0<(N.card:ℝ) := by exact_mod_cast hN0
  let u := a+l/(P.card:ℝ)
  let v := a-l/(N.card:ℝ)
  have hP : (∑ i∈P,x i)=(P.card:ℝ)*u := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hLP
    have H := div_mul_cancel₀ l hPk.ne'
    unfold u
    nlinarith only [hLP,H]
  have hN : (∑ i∈N,x i)=(N.card:ℝ)*v := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hLN
    have H := div_mul_cancel₀ l hNk.ne'
    unfold v
    nlinarith only [hLN,H]
  have hu : 0≤u ∧ u≤1 := by
    have hn := sum_nonneg (fun i (_ : i∈P)=>(hx i).1)
    have hh := sum_le_sum (fun i (_ : i∈P)=>(hx i).2)
    rw [hP] at hn hh
    simp at hh
    exact ⟨nonneg_of_mul_nonneg_right hn hPk,
      le_of_mul_le_mul_left (by simpa using hh) hPk⟩
  have hv : 0≤v := by
    have H := sum_nonneg (fun i (_ : i∈N)=>(hx i).1)
    rw [hN] at H
    exact nonneg_of_mul_nonneg_right H hNk
  have H := split_average_score (I:=Fin n) (by simp; exact hn) P u v hu x hx hs.le hP hN
  let z (i : Fin n) := if i∈P then u else v
  have he (g : ℝ→ℝ) : (∏ i,g (z i))=(g u)^P.card*(g v)^N.card := by
    have A : (∏ i∈P,g (z i))=(g u)^P.card := by
      rw [show (∏ i∈P,g (z i))=∏ i∈P,g u from prod_congr rfl (fun i hi=>by simp [z,hi]),prod_const]
    have B : (∏ i∈N,g (z i))=(g v)^N.card := by
      rw [show (∏ i∈N,g (z i))=∏ i∈N,g v from prod_congr rfl
         (fun i hi=>by simp [z,(mem_sdiff.mp hi).2]),prod_const]
    rw [←prod_sdiff (subset_univ P) (f:=fun i=>g (z i))]
    change (∏ i∈N,g (z i))*(∏ i∈P,g (z i))=_
    rw [A,B,mul_comm]
  have hK : N.card=n-P.card := by omega
  refine ⟨P.card,by omega,by omega,?_,?_⟩
  · have hvb := (div_le_iff₀ hNk).mp (sub_nonneg.mp hv)
    rw [hK] at hvb
    dsimp [a] at hvb
    simpa [div_eq_mul_inv,mul_comm] using hvb
  · change fullScore univ z≤fullScore univ x at H
    unfold fullScore at H
    have hp : (∏ i,z i)=u^P.card*v^N.card := he id
    rw [he (fun t=>1-t),hp] at H
    simp only [id, hK] at H
    simpa [branchScore,a,u,v,l,hK] using H


theorem branch_attained (n k : ℕ) (hn : 4≤n) (hk₀ : 1≤k) (hk₁ : k<n)
    (l : ℝ) (hl₀ : 0≤l) (hl₁ : l≤((n-k:ℕ):ℝ)/n) :
    ∃ x : Fin n→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧
      halfVariation n x=l ∧ fullScore univ x=branchScore n k l := by
  classical
  let a := 1/(n:ℝ)
  let u := a+l/(k:ℝ)
  let v := a-l/((n-k:ℕ):ℝ)
  let P := (univ : Finset (Fin k)).map (Fin.castLEEmb hk₁.le)
  let N := (univ : Finset (Fin n))\P
  let x : Fin n→ℝ := fun i=>if i∈P then u else v
  have hP : P.card=k := by simp [P]
  have hN : N.card=n-k := by simp [N,card_sdiff (subset_univ P),hP]
  have hK : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hR : 0<((n-k:ℕ):ℝ) := by exact_mod_cast (show 0<n-k by omega)
  have hNum : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha : 0≤a := div_nonneg zero_le_one hNum.le
  have ha₁ : a≤1 := (div_le_one hNum).mpr (by exact_mod_cast (show 1≤n by omega))
  have hna : (n:ℝ)*a=1 := by dsimp [a]; rw [←mul_div_assoc,mul_one,div_self hNum.ne']
  have hkr : (k:ℝ)+((n-k:ℕ):ℝ)=n := by exact_mod_cast (show k+(n-k)=n by omega)
  have hud : (l/(k:ℝ))*(k:ℝ)=l := div_mul_cancel₀ _ hK.ne'
  have hvd : (l/((n-k:ℕ):ℝ))*((n-k:ℕ):ℝ)=l := div_mul_cancel₀ _ hR.ne'
  have hlow : l≤a*((n-k:ℕ):ℝ) := by
    simpa [a,div_eq_mul_inv,mul_comm] using hl₁
  have hlmax : l≤1-a := by
    -- Bound the missing positive-side mass using k ≥ 1.
    have H' := mul_nonneg ha (sub_nonneg.mpr (show (1:ℝ)≤k by exact_mod_cast hk₀))
    nlinarith only [H',hlow,hna,congrArg (fun z : ℝ=>a*z) hkr]
  have hu : 0≤u ∧ u≤1 := by
    constructor
    · exact add_nonneg ha (div_nonneg hl₀ hK.le)
    · have H := div_le_self hl₀ (show (1:ℝ)≤k by exact_mod_cast hk₀)
      dsimp [u]
      linarith only [H,hlmax]
  have hv : 0≤v ∧ v≤1 := by
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ hR).mpr hlow)
    · exact (sub_le_self _ (div_nonneg hl₀ hR.le)).trans ha₁
  refine ⟨x,?_,?_,?_,?_⟩
  · intro i
    by_cases h:i∈P <;> simp [x,h,hu,hv]
  · rw [←sum_split P x]
    change (∑ i∈P,x i)+(∑ i∈N,x i)=1
    have H₁ : (∑ i∈P,x i)=(k:ℝ)*u := by
      rw [show (∑ i∈P,x i)=∑ i∈P,u from sum_congr rfl (fun i hi=>by simp [x,hi])]
      simp [sum_const,nsmul_eq_mul,hP]
    have H₂ : (∑ i∈N,x i)=((n-k:ℕ):ℝ)*v := by
      rw [show (∑ i∈N,x i)=∑ i∈N,v from sum_congr rfl (fun i hi=>by simp [x,(mem_sdiff.mp hi).2])]
      simp [sum_const,nsmul_eq_mul,hN]
    rw [H₁,H₂]
    dsimp [u,v]
    nlinarith only [hud,hvd,hna,congrArg (fun z : ℝ=>a*z) hkr]
  · change (∑ i,|x i-a|)/2=l
    rw [←sum_split P (fun i=>|x i-a|)]
    change ((∑ i∈P,|x i-a|)+(∑ i∈N,|x i-a|))/2=l
    have H₁ : (∑ i∈P,|x i-a|)=(k:ℝ)*(l/(k:ℝ)) := by
      rw [show (∑ i∈P,|x i-a|)=∑ i∈P,l/(k:ℝ) from sum_congr rfl (fun i hi=>by
        simp [x,hi,u,abs_of_nonneg (div_nonneg hl₀ hK.le)])]
      simp [sum_const,nsmul_eq_mul,hP]
    have H₂ : (∑ i∈N,|x i-a|)=((n-k:ℕ):ℝ)*(l/((n-k:ℕ):ℝ)) := by
      rw [show (∑ i∈N,|x i-a|)=∑ i∈N,l/((n-k:ℕ):ℝ) from sum_congr rfl (fun i hi=>by
        have hg : a-l/((n-k:ℕ):ℝ)-a=-(l/((n-k:ℕ):ℝ)) := by ring
        simp [x,(mem_sdiff.mp hi).2,v,hg,abs_of_nonneg (div_nonneg hl₀ hR.le)])]
      simp [sum_const,nsmul_eq_mul,hN]
    rw [H₁,H₂]
    nlinarith only [hud,hvd]
  · have he (g : ℝ→ℝ) : (∏ i,g (x i))=(g u)^k*(g v)^(n-k) := by
      have A : (∏ i∈P,g (x i))=(g u)^k := by
        rw [show (∏ i∈P,g (x i))=∏ i∈P,g u from prod_congr rfl (fun i hi=>by simp [x,hi]),prod_const,hP]
      have B : (∏ i∈N,g (x i))=(g v)^(n-k) := by
        rw [show (∏ i∈N,g (x i))=∏ i∈N,g v from prod_congr rfl
           (fun i hi=>by simp [x,(mem_sdiff.mp hi).2]),prod_const,hN]
      rw [←prod_sdiff (subset_univ P) (f:=fun i=>g (x i))]
      change (∏ i∈N,g (x i))*(∏ i∈P,g (x i))=_
      rw [A,B,mul_comm]
    unfold fullScore
    have hxp : (∏ i,x i)=u^k*v^(n-k) := he id
    rw [hxp,he (fun t=>1-t)]
    rfl

#print axioms split_average_score
#print axioms branch_count_exists
#print axioms branch_attained
end
end EvenTVBalance
