import MathProofs.DecisionStoppingTimingDynamicConflictIntegral
namespace DecisionStoppingTiming.DynamicConflict
noncomputable section
open MeasureTheory Set Filter
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
theorem integral_project_upper (a x z:Ω→ℝ)
    (AM:Measurable a) (XM:Measurable x) (ZM:Measurable z)
    (AI:Integrable a μ) (XI:Integrable x μ) (ZI:Integrable z μ)
    (A:∀ᵐ i ∂μ,0≤a i) (X:∀ᵐ i ∂μ,0≤x i) (Z:∀ᵐ i ∂μ,0≤z i ∧ z i≤a i)
    (Q:∫ i,min (a i) (x i) ∂μ≤∫ i,z i ∂μ):
    ∃ w:Ω→ℝ,Measurable w ∧ Integrable w μ ∧ (∀ᵐ i ∂μ,0≤w i ∧ w i≤a i) ∧ (∫ i,w i ∂μ)=(∫ i,z i ∂μ) ∧
      (∀ᵐ i ∂μ,min (a i) (x i)≤w i) ∧
      (∀ᵐ i ∂μ,w i<z i→x i≤w i) ∧ (∀ᵐ i ∂μ,z i<w i→w i≤min (a i) (x i)):=by
  let k (i:Ω):=min (a i) (x i)
  let p (i:Ω):=max (z i-k i) 0
  have KM:Measurable k:=AM.min XM
  have KI:Integrable k μ:=AI.inf XI
  have PM:Measurable p:=(ZM.sub KM).max measurable_const
  have PI:Integrable p μ:=(ZI.sub KI).sup (integrable_zero Ω ℝ μ)
  let P:=∫ i,p i ∂μ
  let s:=∫ i,z i ∂μ-∫ i,k i ∂μ
  have S:0≤s:=sub_nonneg.mpr Q
  have SP:s≤P:=by
    dsimp [s,P]
    rw [←integral_sub ZI KI]
    exact integral_mono_ae (ZI.sub KI) PI (Eventually.of_forall fun i=>le_max_left _ _)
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
  let w (i:Ω):=k i+t*p i
  have K:∀ᵐ i ∂μ,0≤k i ∧ k i≤a i:=by
    filter_upwards [A,X] with i ai xi
    exact ⟨le_min ai xi,min_le_left _ _⟩
  have PP(i:Ω):0≤p i:=le_max_right _ _
  have L(i:Ω):min (z i) (k i)≤w i ∧ w i≤max (z i) (k i):=by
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
  have WM:Measurable w:=KM.add (measurable_const.mul PM)
  have WI:Integrable w μ:=KI.add (PI.const_mul t)
  refine ⟨w,WM,WI,?_,?_,?_,?_,?_⟩
  · filter_upwards [Z,K] with i zi ki
    exact ⟨(le_min zi.1 ki.1).trans (L i).1,(L i).2.trans (max_le zi.2 ki.2)⟩
  · dsimp [w]
    rw [integral_add KI (PI.const_mul t),integral_const_mul]
    change (∫ i,k i ∂μ)+t*P=∫ i,z i ∂μ
    rw [TP];dsimp [s];ring
  · filter_upwards [] with i
    dsimp [w];linarith [mul_nonneg T.1 (PP i)]
  · filter_upwards [Z] with i zi
    intro B
    have E:x i≤a i:=by
      by_contra F
      have J:k i=a i:=min_eq_left (le_of_not_ge F)
      have L':k i≤w i:=by dsimp [w];linarith [mul_nonneg T.1 (PP i)]
      linarith [zi.2]
    have J:k i=x i:=min_eq_right E
    have L':k i≤w i:=by dsimp [w];linarith [mul_nonneg T.1 (PP i)]
    simpa [J] using L'
  · filter_upwards [Z] with i zi
    intro B
    rcases le_total (z i) (k i) with L'|L'
    · exact (L i).2.trans_eq (max_eq_right L')
    · have E: w i≤z i:=(L i).2.trans_eq (max_eq_left L')
      linarith

theorem integral_project_lower (a x z:Ω→ℝ)
    (AM:Measurable a) (XM:Measurable x) (ZM:Measurable z)
    (AI:Integrable a μ) (XI:Integrable x μ) (ZI:Integrable z μ)
    (A:∀ᵐ i ∂μ,0≤a i) (X:∀ᵐ i ∂μ,0≤x i) (Z:∀ᵐ i ∂μ,0≤z i ∧ z i≤a i)
    (Q:∫ i,z i ∂μ≤∫ i,min (a i) (x i) ∂μ):
    ∃ w:Ω→ℝ,Measurable w ∧ Integrable w μ ∧ (∀ᵐ i ∂μ,0≤w i ∧ w i≤a i) ∧ (∫ i,w i ∂μ)=(∫ i,z i ∂μ) ∧
      (∀ᵐ i ∂μ,w i≤min (a i) (x i)) ∧
      (∀ᵐ i ∂μ,w i<z i→x i≤w i) ∧ (∀ᵐ i ∂μ,z i<w i→w i≤min (a i) (x i)):=by
  let k (i:Ω):=min (a i) (x i)
  let p (i:Ω):=max (k i-z i) 0
  have KM:Measurable k:=AM.min XM
  have KI:Integrable k μ:=AI.inf XI
  have PM:Measurable p:=(KM.sub ZM).max measurable_const
  have PI:Integrable p μ:=(KI.sub ZI).sup (integrable_zero Ω ℝ μ)
  let P:=∫ i,p i ∂μ
  let s:=∫ i,k i ∂μ-∫ i,z i ∂μ
  have S:0≤s:=sub_nonneg.mpr Q
  have SP:s≤P:=by
    dsimp [s,P]
    rw [←integral_sub KI ZI]
    exact integral_mono_ae (KI.sub ZI) PI (Eventually.of_forall fun i=>le_max_left _ _)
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
  let w (i:Ω):=k i-t*p i
  have K:∀ᵐ i ∂μ,0≤k i ∧ k i≤a i:=by
    filter_upwards [A,X] with i ai xi
    exact ⟨le_min ai xi,min_le_left _ _⟩
  have PP(i:Ω):0≤p i:=le_max_right _ _
  have L(i:Ω):min (z i) (k i)≤w i ∧ w i≤max (z i) (k i):=by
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
  have WM:Measurable w:=KM.sub (measurable_const.mul PM)
  have WI:Integrable w μ:=KI.sub (PI.const_mul t)
  refine ⟨w,WM,WI,?_,?_,?_,?_,?_⟩
  · filter_upwards [Z,K] with i zi ki
    exact ⟨(le_min zi.1 ki.1).trans (L i).1,(L i).2.trans (max_le zi.2 ki.2)⟩
  · dsimp [w];rw [integral_sub KI (PI.const_mul t),integral_const_mul]
    change (∫ i,k i ∂μ)-t*P=∫ i,z i ∂μ
    rw [TP];dsimp [s];ring
  · filter_upwards [] with i;dsimp [w];linarith [mul_nonneg T.1 (PP i)]
  · filter_upwards [Z] with i zi
    intro B
    have E:k i≤z i:=by
      by_contra F
      have J:=min_eq_left (le_of_not_ge F)
      have V: z i≤w i :=J.symm ▸ (L i).1
      linarith
    have J:k i=w i:=by
      have V:k i≤w i:=(min_eq_right E) ▸ (L i).1
      have V':w i≤k i:=by dsimp [w];linarith [mul_nonneg T.1 (PP i)]
      linarith
    have AX:x i≤a i:=by
      by_contra F
      have Q':k i=a i:=min_eq_left (le_of_not_ge F)
      linarith [zi.2]
    rw [←J];exact le_of_eq (min_eq_right AX).symm
  · filter_upwards [Z] with i zi
    intro B
    dsimp [w];linarith [mul_nonneg T.1 (PP i)]


theorem integral_static_project (a x z:Ω→ℝ) (c h:ℝ)
    (AM:Measurable a) (XM:Measurable x) (ZM:Measurable z)
    (AI:Integrable a μ) (XI:Integrable x μ) (ZI:Integrable z μ)
    (A:∀ᵐ i ∂μ,0≤a i) (X:∀ᵐ i ∂μ,0≤x i) (Z:∀ᵐ i ∂μ,0≤z i ∧ z i≤a i)
    (TOT:(∫ i,a i+x i ∂μ)=1) (C:0≤c) (H:0≤h):
    ∃ w:Ω→ℝ,Measurable w ∧ Integrable w μ ∧ (∀ᵐ i ∂μ,0≤w i ∧ w i≤a i) ∧
      (∫ i,w i ∂μ)=(∫ i,z i ∂μ) ∧
      (∫ i,min (w i) (x i) ∂μ)=min (∫ i,z i ∂μ) (∫ i,min (a i) (x i) ∂μ) ∧
      (∫ i,genRow (a i) (x i) c h (w i) ∂μ)-(∫ i,genRow (a i) (x i) c h (z i) ∂μ)≤(3-2*Real.sqrt 2)/8:=by
  rcases le_total (∫ i,min (a i) (x i) ∂μ) (∫ i,z i ∂μ) with Q|Q
  · obtain ⟨w,WM,WI,W,BAL,K,D,R⟩:=integral_project_upper a x z AM XM ZM AI XI ZI A X Z Q
    refine ⟨w,WM,WI,W,BAL,?_,?_⟩
    · rw [min_eq_right Q]
      apply integral_congr_ae
      filter_upwards [W,K] with i wi ki
      rcases le_total (a i) (x i) with L|L
      · have E:w i=a i:=by rw [min_eq_left L] at ki;linarith [wi.2]
        rw [E]
      · rw [min_eq_right L] at ki
        rw [min_eq_right ki,min_eq_right L]
    · have B:=integral_transport_upper a x z w c h AM XM ZM WM AI XI ZI WI A X Z W TOT BAL.symm D R C H
      unfold localGap at B
      rw [integral_sub (genRow_integrable a x w c h AI XI WI) (genRow_integrable a x z c h AI XI ZI)] at B
      exact B
  · obtain ⟨w,WM,WI,W,BAL,K,D,R⟩:=integral_project_lower a x z AM XM ZM AI XI ZI A X Z Q
    refine ⟨w,WM,WI,W,BAL,?_,?_⟩
    · rw [min_eq_left Q,←BAL]
      apply integral_congr_ae
      filter_upwards [K] with i ki
      exact min_eq_left (ki.trans (min_le_right _ _))
    · have B:=integral_transport_upper a x z w c h AM XM ZM WM AI XI ZI WI A X Z W TOT BAL.symm D R C H
      unfold localGap at B
      rw [integral_sub (genRow_integrable a x w c h AI XI WI) (genRow_integrable a x z c h AI XI ZI)] at B
      exact B

#print axioms integral_static_project
end
end DecisionStoppingTiming.DynamicConflict
