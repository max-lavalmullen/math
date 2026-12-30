import MathProofs.DecisionStoppingTimingDynamicConflictFinite
namespace DecisionStoppingTiming.DynamicConflict
noncomputable section
open Finset
variable {ι:Type*}

theorem project_upper (I:Finset ι) (a x z:ι→ℝ)
    (A:∀ i∈I,0≤a i) (X:∀ i∈I,0≤x i) (Z:∀ i∈I,0≤z i ∧ z i≤a i)
    (Q:∑ i∈I,min (a i) (x i)≤∑ i∈I,z i):
    ∃ w:ι→ℝ,(∀ i∈I,0≤w i ∧ w i≤a i) ∧ (∑ i∈I,w i)=(∑ i∈I,z i) ∧
      (∀ i∈I,min (a i) (x i)≤w i) ∧
      (∀ i∈I,w i<z i→x i≤w i) ∧ (∀ i∈I,z i<w i→w i≤min (a i) (x i)):=by
  let k (i:ι):=min (a i) (x i)
  let p (i:ι):=max (z i-k i) 0
  let P:=∑ i∈I,p i
  let s:=∑ i∈I,z i-∑ i∈I,k i
  have S:0≤s:=sub_nonneg.mpr Q
  have SP:s≤P:=by
    dsimp [s,P,p]
    rw [←sum_sub_distrib]
    exact sum_le_sum fun i _=>le_max_left _ _
  let t:=if P=0 then 0 else s/P
  have T:0≤t ∧ t≤1:=by
    by_cases E:P=0
    · simp [t,E]
    · have PP:0<P:=lt_of_le_of_ne (S.trans SP) (Ne.symm E)
      simp only [t,if_neg E]
      exact ⟨div_nonneg S PP.le,(div_le_one PP).2 SP⟩
  have TP:t*P=s:=by
    by_cases E:P=0
    · simp [t,E];linarith
    · simp only [t,if_neg E]
      field_simp
  let w (i:ι):=k i+t*p i
  have K(i:ι)(hi:i∈I):0≤k i ∧ k i≤a i:=⟨le_min (A i hi) (X i hi),min_le_left _ _⟩
  have PP(i:ι):0≤p i:=le_max_right _ _
  have L(i:ι)(hi:i∈I):min (z i) (k i)≤w i ∧ w i≤max (z i) (k i):=by
    have H1:0≤t*p i:=mul_nonneg T.1 (PP i)
    have H2:t*p i≤p i:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right T.2 (PP i)
    constructor
    · dsimp [w];linarith [min_le_right (z i) (k i)]
    · have E:k i+p i=max (z i) (k i):=by
        unfold p
        rcases le_total (z i) (k i) with L|L
        · rw [max_eq_right (sub_nonpos.mpr L),max_eq_right L,add_zero]
        · rw [max_eq_left (sub_nonneg.mpr L),max_eq_left L];ring
      dsimp [w];linarith
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨(le_min (Z i hi).1 (K i hi).1).trans (L i hi).1,(L i hi).2.trans (max_le (Z i hi).2 (K i hi).2)⟩
  · dsimp [w]
    rw [sum_add_distrib,←mul_sum]
    change (∑ i∈I,k i)+t*P=∑ i∈I,z i
    rw [TP];dsimp [s];ring
  · intro i hi
    dsimp [w];linarith [mul_nonneg T.1 (PP i)]
  · intro i hi B
    have E:x i≤a i:=by
      by_contra F
      have J:k i=a i:=min_eq_left (le_of_not_ge F)
      have L':k i≤w i:=by dsimp [w];linarith [mul_nonneg T.1 (PP i)]
      linarith [(Z i hi).2]
    have J:k i=x i:=min_eq_right E
    have L':k i≤w i:=by dsimp [w];linarith [mul_nonneg T.1 (PP i)]
    simpa [J] using L'
  · intro i hi B
    rcases le_total (z i) (k i) with L'|L'
    · exact (L i hi).2.trans_eq (max_eq_right L')
    · have E: w i≤z i:=(L i hi).2.trans_eq (max_eq_left L')
      linarith

theorem project_lower (I:Finset ι) (a x z:ι→ℝ)
    (A:∀ i∈I,0≤a i) (X:∀ i∈I,0≤x i) (Z:∀ i∈I,0≤z i ∧ z i≤a i)
    (Q:∑ i∈I,z i≤∑ i∈I,min (a i) (x i)):
    ∃ w:ι→ℝ,(∀ i∈I,0≤w i ∧ w i≤a i) ∧ (∑ i∈I,w i)=(∑ i∈I,z i) ∧
      (∀ i∈I,w i≤min (a i) (x i)) ∧
      (∀ i∈I,w i<z i→x i≤w i) ∧ (∀ i∈I,z i<w i→w i≤min (a i) (x i)):=by
  let k (i:ι):=min (a i) (x i)
  let p (i:ι):=max (k i-z i) 0
  let P:=∑ i∈I,p i
  let s:=∑ i∈I,k i-∑ i∈I,z i
  have S:0≤s:=sub_nonneg.mpr Q
  have SP:s≤P:=by
    dsimp [s,P,p];rw [←sum_sub_distrib];exact sum_le_sum fun i _=>le_max_left _ _
  let t:=if P=0 then 0 else s/P
  have T:0≤t ∧ t≤1:=by
    by_cases E:P=0
    · simp [t,E]
    · have PP:0<P:=lt_of_le_of_ne (S.trans SP) (Ne.symm E)
      simp only [t,if_neg E]
      exact ⟨div_nonneg S PP.le,(div_le_one PP).2 SP⟩
  have TP:t*P=s:=by
    by_cases E:P=0
    · simp [t,E];linarith
    · simp only [t,if_neg E];field_simp
  let w (i:ι):=k i-t*p i
  have K(i:ι)(hi:i∈I):0≤k i ∧ k i≤a i:=⟨le_min (A i hi) (X i hi),min_le_left _ _⟩
  have PP(i:ι):0≤p i:=le_max_right _ _
  have L(i:ι)(hi:i∈I):min (z i) (k i)≤w i ∧ w i≤max (z i) (k i):=by
    have H1:0≤t*p i:=mul_nonneg T.1 (PP i)
    have H2:t*p i≤p i:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right T.2 (PP i)
    constructor
    · have E:k i-p i=min (z i) (k i):=by
        unfold p
        rcases le_total (z i) (k i) with L|L
        · rw [max_eq_left (sub_nonneg.mpr L),min_eq_left L];ring
        · rw [max_eq_right (sub_nonpos.mpr L),min_eq_right L,sub_zero]
      dsimp [w];linarith
    · dsimp [w];linarith [le_max_right (z i) (k i)]
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨(le_min (Z i hi).1 (K i hi).1).trans (L i hi).1,(L i hi).2.trans (max_le (Z i hi).2 (K i hi).2)⟩
  · dsimp [w];rw [sum_sub_distrib,←mul_sum]
    change (∑ i∈I,k i)-t*P=∑ i∈I,z i
    rw [TP];dsimp [s];ring
  · intro i hi;dsimp [w];linarith [mul_nonneg T.1 (PP i)]
  · intro i hi B
    have E:k i≤z i:=by
      by_contra F
      have J:=min_eq_left (le_of_not_ge F)
      have V: z i≤w i :=J.symm ▸ (L i hi).1
      linarith
    have J:k i=w i:=by
      have V:k i≤w i:=(min_eq_right E) ▸ (L i hi).1
      have V':w i≤k i:=by dsimp [w];linarith [mul_nonneg T.1 (PP i)]
      linarith
    have AX:x i≤a i:=by
      by_contra F
      have Q':k i=a i:=min_eq_left (le_of_not_ge F)
      linarith [(Z i hi).2]
    rw [←J];exact le_of_eq (min_eq_right AX).symm
  · intro i hi B
    dsimp [w];linarith [mul_nonneg T.1 (PP i)]

theorem static_overlap (I:Finset ι) (a x z:ι→ℝ)
    (Z:∀ i∈I,z i≤a i):
    ∑ i∈I,min (z i) (x i)≤min (∑ i∈I,z i) (∑ i∈I,min (a i) (x i)):=by
  exact le_min (sum_le_sum fun i _=>min_le_left _ _) (sum_le_sum fun i hi=>min_le_min_right _ (Z i hi))

theorem static_project_with_bound (I:Finset ι) (a x z:ι→ℝ) (c h:ℝ)
    (A:∀ i∈I,0≤a i) (X:∀ i∈I,0≤x i) (Z:∀ i∈I,0≤z i ∧ z i≤a i)
    (TOT:∑ i∈I,(a i+x i)=1) (C:0≤c) (H:0≤h):
    ∃ w:ι→ℝ,(∀ i∈I,0≤w i ∧ w i≤a i) ∧ (∑ i∈I,w i)=(∑ i∈I,z i) ∧
      (∑ i∈I,min (w i) (x i))=min (∑ i∈I,z i) (∑ i∈I,min (a i) (x i)) ∧
      (∑ i∈I,genRow (a i) (x i) c h (w i))-(∑ i∈I,genRow (a i) (x i) c h (z i))≤(3-2*Real.sqrt 2)/8:=by
  rcases le_total (∑ i∈I,min (a i) (x i)) (∑ i∈I,z i) with Q|Q
  · obtain ⟨w,W,BAL,K,D,R⟩:=project_upper I a x z A X Z Q
    refine ⟨w,W,BAL,?_,?_⟩
    · rw [min_eq_right Q]
      apply sum_congr rfl;intro i hi
      rcases le_total (a i) (x i) with L|L
      · have E:w i=a i:=by have J:=K i hi;rw [min_eq_left L] at J;linarith [(W i hi).2]
        rw [E]
      · have E:=K i hi;rw [min_eq_right L] at E
        rw [min_eq_right E,min_eq_right L]
    · have B:=transport_upper I a x z w c h A X Z W TOT BAL.symm D R C H
      simpa only [localGap,sum_sub_distrib] using B
  · obtain ⟨w,W,BAL,K,D,R⟩:=project_lower I a x z A X Z Q
    refine ⟨w,W,BAL,?_,?_⟩
    · rw [min_eq_left Q,←BAL]
      exact sum_congr rfl fun i hi=>min_eq_left ((K i hi).trans (min_le_right _ _))
    · have B:=transport_upper I a x z w c h A X Z W TOT BAL.symm D R C H
      simpa only [localGap,sum_sub_distrib] using B

#print axioms static_project_with_bound
#print axioms static_overlap
end
end DecisionStoppingTiming.DynamicConflict
