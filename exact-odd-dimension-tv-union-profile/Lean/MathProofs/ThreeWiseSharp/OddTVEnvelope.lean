import MathProofs.ThreeWiseSharp.OddTVLaw
import MathProofs.ThreeWiseSharp.EvenTVReduction

namespace OddTVBranch
open scoped BigOperators
open Finset
open EvenTVBalance
noncomputable section

def base (m : ℕ) : ℝ := 1/((m+1:ℕ):ℝ)
def levelScore (m j : ℕ) (w u v : ℝ) : ℝ :=
  w+(1-w)*(1-(1-u)^j*(1-v)^(m-j)+u^j*v^(m-j))

structure Feasible (m j : ℕ) (l w u v : ℝ) : Prop where
  jle : j≤m
  wa : base m≤w
  wone : w≤1
  ua : base m≤u
  uw : u≤w
  vzero : 0≤v
  va : v≤base m
  upperMass : w-base m+(j:ℝ)*(u-base m)=l
  lowerMass : ((m-j:ℕ):ℝ)*(base m-v)=l

theorem split_deficits {m : ℕ} (x : Fin m→ℝ) (a d l : ℝ)
    (hd : 0≤d) (hs : d+(∑ i,(x i-a))=0)
    (hl : (d+(∑ i,|x i-a|))/2=l) :
    let P := (univ : Finset (Fin m)).filter (fun i=>a≤x i)
    let N := univ\P
    d+(∑ i∈P,(x i-a))=l ∧ (∑ i∈N,(x i-a))=-l := by
  let P := (univ : Finset (Fin m)).filter (fun i=>a≤x i)
  let N := univ\P
  have hp : (∑ i∈P,|x i-a|)=∑ i∈P,(x i-a) :=
    by
      apply sum_congr rfl
      intro i hi
      exact abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp (show i∈P from hi)).2)
  have hn : (∑ i∈N,|x i-a|)= -(∑ i∈N,(x i-a)) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    apply abs_of_nonpos
    have h : ¬a≤x i := by intro H; exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,H⟩)
    exact sub_nonpos.mpr (le_of_not_ge h)
  have H := sum_split P (fun i=>(x i-a))
  have K := sum_split P (fun i=>|x i-a|)
  change (∑ i∈P,(x i-a))+(∑ i∈N,(x i-a))=∑ i,(x i-a) at H
  change (∑ i∈P,|x i-a|)+(∑ i∈N,|x i-a|)=∑ i,|x i-a| at K
  constructor <;> linarith only [hp,hn,H,K,hs,hl]

theorem two_level_product {m : ℕ} (P : Finset (Fin m)) (u v : ℝ) (g : ℝ→ℝ) :
    (∏ i,g (if i∈P then u else v))=(g u)^P.card*(g v)^(m-P.card) := by
  classical
  let N := univ\P
  let z (i : Fin m) := if i∈P then u else v
  have hN : N.card=m-P.card := by simp [N,card_sdiff (subset_univ P)]
  have A : (∏ i∈P,g (z i))=(g u)^P.card := by
    rw [show (∏ i∈P,g (z i))=∏ i∈P,g u from prod_congr rfl (fun i hi=>by simp [z,hi]),prod_const]
  have B : (∏ i∈N,g (z i))=(g v)^N.card := by
    rw [show (∏ i∈N,g (z i))=∏ i∈N,g v from prod_congr rfl (fun i hi=>by
      simp [z,(mem_sdiff.mp hi).2]),prod_const]
  change (∏ i,g (z i))=_
  rw [←prod_sdiff (subset_univ P) (f:=fun i=>g (z i))]
  change (∏ i∈N,g (z i))*(∏ i∈P,g (z i))=_
  rw [A,B,hN,mul_comm]

theorem sum_base (m : ℕ) : (((m+1:ℕ):ℝ))*base m=1 := by
  unfold base
  rw [←mul_div_assoc,mul_one,div_self (by positivity)]

theorem base_nonneg (m : ℕ) : 0≤base m := by unfold base; positivity

theorem odd_level_lower (m : ℕ) (hm : m=2 ∨ 4≤m)
    (x : Fin (m+1)→ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hs : (∑ i,x i)=1)
    (k : Fin (m+1)) (hk : ∀ i,x i≤x k) (l : ℝ) (hl : halfVariation (m+1) x=l) :
    ∃ j u v, Feasible m j l (x k) u v ∧ levelScore m j (x k) u v≤oddScore m k x := by
  classical
  let w := x k
  let a := base m
  let y := residual m k x
  let P := (univ : Finset (Fin m)).filter (fun i=>a≤y i)
  let N := univ\P
  let j := P.card
  let r := N.card
  let u := if j=0 then a else (∑ i∈P,y i)/(j:ℝ)
  let v := if r=0 then a else (∑ i∈N,y i)/(r:ℝ)
  have hjm : j≤m := by simpa [j] using card_le_univ P
  have hr : r=m-j := by simp [r,N,j,card_sdiff (subset_univ P)]
  have hna : ((m:ℝ)+1)*a=1 := by simpa [a] using sum_base m
  have hy : ∀ i,0≤y i ∧ y i≤1 := fun i=>hx _
  have hyw : ∀ i,y i≤w := fun i=>hk _
  have hwa : a≤w := by
    have H := sum_le_sum (s:=univ) (fun i _=>hk i)
    rw [hs,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at H
    have HH : ((m:ℝ)+1)*a≤((m:ℝ)+1)*w := by simpa only [hna] using H
    exact le_of_mul_le_mul_left HH (by positivity)
  have hsum : w+(∑ i,y i)=1 := by
    have H := residual_sum m k x
    change (∑ i,y i)=(∑ i,x i)-w at H
    rw [hs] at H
    linarith
  have hsres : (∑ i,y i)≤1 := by linarith only [hsum,(hx k).1]
  have hsumD : w-a+(∑ i,(y i-a))=0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    nlinarith only [hna,hsum]
  have habs : (w-a+(∑ i,|y i-a|))/2=l := by
    unfold halfVariation at hl
    rw [Fin.sum_univ_succAbove (fun i=>|x i-1/((m+1:ℕ):ℝ)|) k] at hl
    change (|w-a|+(∑ i,|y i-a|))/2=l at hl
    simpa only [abs_of_nonneg (sub_nonneg.mpr hwa)] using hl
  obtain ⟨hPP,hNN⟩:=split_deficits y a (w-a) l (sub_nonneg.mpr hwa) hsumD habs
  have hP : (∑ i∈P,y i)=(j:ℝ)*u := by
    by_cases H : j=0
    · have e : P=∅ := card_eq_zero.mp H
      simp [e,H,u]
    · have hJ : (j:ℝ)≠0 := by exact_mod_cast H
      unfold u
      rw [if_neg H,mul_comm,div_mul_cancel₀ _ hJ]
  have hN : (∑ i∈N,y i)=(r:ℝ)*v := by
    by_cases H : r=0
    · have e : N=∅ := card_eq_zero.mp H
      simp [e,H,v]
    · have hR : (r:ℝ)≠0 := by exact_mod_cast H
      unfold v
      rw [if_neg H,mul_comm,div_mul_cancel₀ _ hR]
  have hu : a≤u ∧ u≤w := by
    by_cases H : j=0
    · simp [u,H,hwa]
    · have hJ : (0:ℝ)<j := by exact_mod_cast Nat.pos_of_ne_zero H
      have A := sum_le_sum (s:=P) (fun i hi=>(mem_filter.mp hi).2)
      have B := sum_le_sum (s:=P) (fun i _=>hyw i)
      rw [hP] at A B
      simp only [sum_const,nsmul_eq_mul] at A B
      exact ⟨le_of_mul_le_mul_left A hJ,le_of_mul_le_mul_left B hJ⟩
  have hv : 0≤v ∧ v≤a := by
    by_cases H : r=0
    · simp [v,H,a,base_nonneg]
    · have hR : (0:ℝ)<r := by exact_mod_cast Nat.pos_of_ne_zero H
      have A := sum_nonneg (s:=N) (fun i hi=>(hy i).1)
      have B := sum_le_sum (s:=N) (fun i hi=>show y i≤a from le_of_not_ge (fun H=>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,H⟩)))
      rw [hN] at A B
      simp only [sum_const,nsmul_eq_mul] at B
      exact ⟨nonneg_of_mul_nonneg_right A hR,le_of_mul_le_mul_left B hR⟩
  change w-a+(∑ i∈P,(y i-a))=l at hPP
  change (∑ i∈N,(y i-a))=-l at hNN
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hP] at hPP
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hN] at hNN
  have hupper : w-a+(j:ℝ)*(u-a)=l := by nlinarith only [hPP,show P.card=j from rfl]
  have hlower : ((m-j:ℕ):ℝ)*(a-v)=l := by
    change (r:ℝ)*v-(r:ℝ)*a=-l at hNN
    rw [←hr]
    nlinarith only [hNN]
  refine ⟨j,u,v,⟨hjm,hwa,(hx k).2,hu.1,hu.2,hv.1,hv.2,hupper,hlower⟩,?_⟩
  have H : fullScore univ (fun i=>if i∈P then u else v)≤fullScore univ y := by
    rcases hm with h|h
    · subst m
      let z (i : Fin 2) := if i∈P then u else v
      have hZP : (∑ i∈P,z i)=(j:ℝ)*u := by
        rw [show (∑ i∈P,z i)=∑ i∈P,u from sum_congr rfl (fun i hi=>by simp [z,hi])]
        simp [j,sum_const,nsmul_eq_mul]
      have hZN : (∑ i∈N,z i)=(r:ℝ)*v := by
        rw [show (∑ i∈N,z i)=∑ i∈N,v from sum_congr rfl (fun i hi=>by simp [z,(mem_sdiff.mp hi).2])]
        simp [r,sum_const,nsmul_eq_mul]
      have S : (∑ i,z i)=(∑ i,y i) := by
        rw [←sum_split P z,←sum_split P y]
        change (∑ i∈P,z i)+(∑ i∈N,z i)=(∑ i∈P,y i)+(∑ i∈N,y i)
        rw [hZP,hZN,hP,hN]
      have E (f : Fin 2→ℝ) : fullScore univ f=∑ i,f i := by
        unfold fullScore
        rw [Fin.prod_univ_two,Fin.prod_univ_two,Fin.sum_univ_two]
        ring
      change fullScore univ z≤fullScore univ y
      rw [E,E,S]
    · exact split_average_score (I:=Fin m) (by simpa using h) P u v
        ⟨(base_nonneg m).trans hu.1,hu.2.trans (hx k).2⟩ y hy hsres hP hN
  unfold fullScore at H
  have hprod : (∏ i : Fin m,if i∈P then u else v)=u^P.card*v^(m-P.card) := by
    simpa only [id_eq] using two_level_product P u v id
  rw [two_level_product P u v (fun t=>1-t),hprod] at H
  change 1-(1-u)^j*(1-v)^(m-j)+u^j*v^(m-j) ≤ fullScore univ y at H
  exact add_le_add_left (mul_le_mul_of_nonneg_left H (sub_nonneg.mpr (hx k).2)) _

#print axioms odd_level_lower
end
end OddTVBranch
