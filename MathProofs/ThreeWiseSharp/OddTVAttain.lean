import MathProofs.ThreeWiseSharp.OddTVEnvelope

namespace OddTVBranch
open scoped BigOperators
open Finset
open EvenTVBalance
noncomputable section

theorem odd_level_attained (m j : ℕ) (l w u v : ℝ) (hf : Feasible m j l w u v) :
    ∃ x : Fin (m+1)→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧
      halfVariation (m+1) x=l ∧ x 0=w ∧ (∀ i,x i≤x 0) ∧
      oddScore m 0 x=levelScore m j w u v := by
  classical
  let a := base m
  let P := (univ : Finset (Fin j)).map (Fin.castLEEmb hf.jle)
  let N := (univ : Finset (Fin m))\P
  let z (i : Fin m) := if i∈P then u else v
  let x : Fin (m+1)→ℝ := Fin.cases w z
  have hP : P.card=j := by simp [P]
  have hN : N.card=m-j := by simp [N,card_sdiff (subset_univ P),hP]
  have hx0 : x 0=w := rfl
  have hxu (i : Fin m) : x i.succ=z i := rfl
  have ha : 0≤a := base_nonneg m
  have hum : 0≤u ∧ u≤w := ⟨ha.trans hf.ua,hf.uw⟩
  have hvm : 0≤v ∧ v≤w := ⟨hf.vzero,hf.va.trans hf.wa⟩
  have hz (i : Fin m) : 0≤z i ∧ z i≤w := by
    by_cases h:i∈P <;> simp [z,h,hum,hvm]
  have hna : ((m:ℝ)+1)*a=1 := by simpa [a] using sum_base m
  have hjr : (j:ℝ)+((m-j:ℕ):ℝ)=m := by exact_mod_cast (show j+(m-j)=m by have := hf.jle; omega)
  have hjra := congrArg (fun t : ℝ=>t*a) hjr
  refine ⟨x,?_,?_,?_,hx0,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun i=>?_) i
    · exact ⟨ha.trans hf.wa,hf.wone⟩
    · rw [hxu]
      exact ⟨(hz i).1,(hz i).2.trans hf.wone⟩
  · rw [Fin.sum_univ_succ,hx0]
    simp only [hxu]
    rw [←sum_split P z]
    change w+((∑ i∈P,z i)+(∑ i∈N,z i))=1
    have H₁ : (∑ i∈P,z i)=(j:ℝ)*u := by
      rw [show (∑ i∈P,z i)=∑ i∈P,u from sum_congr rfl (fun i hi=>by simp [z,hi])]
      simp [sum_const,nsmul_eq_mul,hP]
    have H₂ : (∑ i∈N,z i)=((m-j:ℕ):ℝ)*v := by
      rw [show (∑ i∈N,z i)=∑ i∈N,v from sum_congr rfl (fun i hi=>by simp [z,(mem_sdiff.mp hi).2])]
      simp [sum_const,nsmul_eq_mul,hN]
    rw [H₁,H₂]
    nlinarith only [hf.upperMass,hf.lowerMass,hna,hjra]
  · change (∑ i,|x i-a|)/2=l
    rw [Fin.sum_univ_succ,hx0,abs_of_nonneg (sub_nonneg.mpr hf.wa)]
    simp only [hxu]
    rw [←sum_split P (fun i=>|z i-a|)]
    change (w-a+((∑ i∈P,|z i-a|)+(∑ i∈N,|z i-a|)))/2=l
    have H₁ : (∑ i∈P,|z i-a|)=(j:ℝ)*(u-a) := by
      rw [show (∑ i∈P,|z i-a|)=∑ i∈P,(u-a) from sum_congr rfl (fun i hi=>by
        rw [show z i=u by simp [z,hi],abs_of_nonneg (sub_nonneg.mpr (show a≤u from hf.ua))])]
      simp only [sum_const,nsmul_eq_mul,hP]
    have H₂ : (∑ i∈N,|z i-a|)=((m-j:ℕ):ℝ)*(a-v) := by
      rw [show (∑ i∈N,|z i-a|)=∑ i∈N,(a-v) from sum_congr rfl (fun i hi=>by
        rw [show z i=v by simp [z,(mem_sdiff.mp hi).2],abs_of_nonpos (sub_nonpos.mpr (show v≤a from hf.va)),neg_sub])]
      simp only [sum_const,nsmul_eq_mul,hN]
    rw [H₁,H₂]
    linarith only [hf.upperMass,hf.lowerMass]
  · intro i
    refine Fin.cases le_rfl (fun i=>?_) i
    rw [hxu,hx0]
    exact (hz i).2
  · have H : residual m 0 x=z := by
      funext i
      unfold residual
      rw [Fin.succAbove_zero_apply,hxu]
    unfold oddScore levelScore
    rw [hx0,H]
    unfold fullScore
    change w+(1-w)*(1-(∏ i : Fin m, (1-(if i∈P then u else v)))+
      (∏ i : Fin m,(if i∈P then u else v)))=_
    have hprod : (∏ i : Fin m,(if i∈P then u else v))=u^P.card*v^(m-P.card) := by
      simpa only [id_eq] using two_level_product P u v id
    rw [two_level_product P u v (fun t=>1-t),hprod,hP]

#print axioms odd_level_attained
end
end OddTVBranch
