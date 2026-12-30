import MathProofs.DecisionStoppingTimingDynamicConflictProject
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace DecisionStoppingTiming.DynamicConflict
noncomputable section
open MeasureTheory Set Filter
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}

theorem genRow_measurable (a x z:Ω→ℝ) (c h:ℝ)
    (A:Measurable a) (X:Measurable x) (Z:Measurable z):
    Measurable (fun i=>genRow (a i) (x i) c h (z i)):=by
  unfold genRow
  fun_prop

theorem genRow_integrable (a x z:Ω→ℝ) (c h:ℝ)
    (A:Integrable a μ) (X:Integrable x μ) (Z:Integrable z μ):
    Integrable (fun i=>genRow (a i) (x i) c h (z i)) μ:=by
  unfold genRow
  have K:=A.inf X
  have M:Integrable (fun i=>c*(a i+x i)) μ:=(A.add X).const_mul c
  exact (integrable_zero Ω ℝ μ).sup (((K.sub Z).sub M).sup ((((X.const_mul (1-h)).sub (Z.const_mul h)).sub M).sub (X.sub K)))

theorem int_if (p:Ω→Prop) [DecidablePred p] (S:MeasurableSet {i|p i}) (f g:Ω→ℝ)
    (F:Integrable f μ) (G:Integrable g μ):Integrable (fun i=>if p i then f i else g i) μ:=by
  classical
  exact Integrable.piecewise (s:={i|p i}) S F.integrableOn G.integrableOn

theorem stat_integrable (a x z w:Ω→ℝ) (c h:ℝ)
    (AM:Measurable a) (XM:Measurable x) (ZM:Measurable z) (WM:Measurable w)
    (A:Integrable a μ) (X:Integrable x μ) (Z:Integrable z μ) (W:Integrable w μ):
    let s i:=transferStats (a i) (x i) c h (z i) (w i)
    Integrable (fun i=>(s i).m) μ ∧ Integrable (fun i=>(s i).x) μ ∧
    Integrable (fun i=>(s i).d) μ ∧ Integrable (fun i=>(s i).r0) μ ∧
    Integrable (fun i=>(s i).ra) μ ∧ Integrable (fun i=>(s i).n) μ ∧
    Integrable (fun i=>(s i).p) μ:=by
  have D:MeasurableSet {i|w i<z i}:=measurableSet_lt WM ZM
  have R:MeasurableSet {i|z i<w i}:=measurableSet_lt ZM WM
  have G:MeasurableSet {i|0<genRow (a i) (x i) c h (w i)}:=
    measurableSet_lt measurable_const (genRow_measurable a x w c h AM XM WM)
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have E:(fun i=>(transferStats (a i) (x i) c h (z i) (w i)).m)=
        (fun i=>if w i<z i then if 0<genRow (a i) (x i) c h (w i) then a i+x i else 0
          else if z i<w i then if 0<genRow (a i) (x i) c h (w i) then 0 else 0 else 0):=by
      funext i;unfold transferStats;split_ifs <;> rfl
    rw [E]
    apply int_if _ D
    · apply int_if _ G <;> first | exact A.add X | exact X | exact Z.sub W | exact integrable_zero Ω ℝ μ
    · apply int_if _ R
      · apply int_if _ G <;> first | exact W.sub Z | exact A.add X | exact integrable_zero Ω ℝ μ
      · exact integrable_zero Ω ℝ μ
  · have E:(fun i=>(transferStats (a i) (x i) c h (z i) (w i)).x)=
        (fun i=>if w i<z i then if 0<genRow (a i) (x i) c h (w i) then x i else 0
          else if z i<w i then if 0<genRow (a i) (x i) c h (w i) then 0 else 0 else 0):=by
      funext i;unfold transferStats;split_ifs <;> rfl
    rw [E]
    apply int_if _ D
    · apply int_if _ G <;> first | exact A.add X | exact X | exact Z.sub W | exact integrable_zero Ω ℝ μ
    · apply int_if _ R
      · apply int_if _ G <;> first | exact W.sub Z | exact A.add X | exact integrable_zero Ω ℝ μ
      · exact integrable_zero Ω ℝ μ
  · have E:(fun i=>(transferStats (a i) (x i) c h (z i) (w i)).d)=
        (fun i=>if w i<z i then if 0<genRow (a i) (x i) c h (w i) then z i-w i else 0
          else if z i<w i then if 0<genRow (a i) (x i) c h (w i) then 0 else 0 else 0):=by
      funext i;unfold transferStats;split_ifs <;> rfl
    rw [E]
    apply int_if _ D
    · apply int_if _ G <;> first | exact A.add X | exact X | exact Z.sub W | exact integrable_zero Ω ℝ μ
    · apply int_if _ R
      · apply int_if _ G <;> first | exact W.sub Z | exact A.add X | exact integrable_zero Ω ℝ μ
      · exact integrable_zero Ω ℝ μ
  · have E:(fun i=>(transferStats (a i) (x i) c h (z i) (w i)).r0)=
        (fun i=>if w i<z i then if 0<genRow (a i) (x i) c h (w i) then 0 else 0
          else if z i<w i then if 0<genRow (a i) (x i) c h (w i) then 0 else w i-z i else 0):=by
      funext i;unfold transferStats;split_ifs <;> rfl
    rw [E]
    apply int_if _ D
    · apply int_if _ G <;> first | exact A.add X | exact X | exact Z.sub W | exact integrable_zero Ω ℝ μ
    · apply int_if _ R
      · apply int_if _ G <;> first | exact W.sub Z | exact A.add X | exact integrable_zero Ω ℝ μ
      · exact integrable_zero Ω ℝ μ
  · have E:(fun i=>(transferStats (a i) (x i) c h (z i) (w i)).ra)=
        (fun i=>if w i<z i then if 0<genRow (a i) (x i) c h (w i) then 0 else 0
          else if z i<w i then if 0<genRow (a i) (x i) c h (w i) then w i-z i else 0 else 0):=by
      funext i;unfold transferStats;split_ifs <;> rfl
    rw [E]
    apply int_if _ D
    · apply int_if _ G <;> first | exact A.add X | exact X | exact Z.sub W | exact integrable_zero Ω ℝ μ
    · apply int_if _ R
      · apply int_if _ G <;> first | exact W.sub Z | exact A.add X | exact integrable_zero Ω ℝ μ
      · exact integrable_zero Ω ℝ μ
  · have E:(fun i=>(transferStats (a i) (x i) c h (z i) (w i)).n)=
        (fun i=>if w i<z i then if 0<genRow (a i) (x i) c h (w i) then 0 else 0
          else if z i<w i then if 0<genRow (a i) (x i) c h (w i) then 0 else a i+x i else 0):=by
      funext i;unfold transferStats;split_ifs <;> rfl
    rw [E]
    apply int_if _ D
    · apply int_if _ G <;> first | exact A.add X | exact X | exact Z.sub W | exact integrable_zero Ω ℝ μ
    · apply int_if _ R
      · apply int_if _ G <;> first | exact W.sub Z | exact A.add X | exact integrable_zero Ω ℝ μ
      · exact integrable_zero Ω ℝ μ
  · have E:(fun i=>(transferStats (a i) (x i) c h (z i) (w i)).p)=
        (fun i=>if w i<z i then if 0<genRow (a i) (x i) c h (w i) then z i-w i else z i-w i
          else if z i<w i then if 0<genRow (a i) (x i) c h (w i) then 0 else 0 else 0):=by
      funext i;unfold transferStats;split_ifs <;> rfl
    rw [E]
    apply int_if _ D
    · apply int_if _ G <;> first | exact A.add X | exact X | exact Z.sub W | exact integrable_zero Ω ℝ μ
    · apply int_if _ R
      · apply int_if _ G <;> first | exact W.sub Z | exact A.add X | exact integrable_zero Ω ℝ μ
      · exact integrable_zero Ω ℝ μ

theorem integral_transport_upper (a x z w:Ω→ℝ) (c h:ℝ)
    (AM:Measurable a) (XM:Measurable x) (ZM:Measurable z) (WM:Measurable w)
    (AI:Integrable a μ) (XI:Integrable x μ) (ZI:Integrable z μ) (WI:Integrable w μ)
    (A:∀ᵐ i ∂μ,0≤a i) (X:∀ᵐ i ∂μ,0≤x i)
    (Z:∀ᵐ i ∂μ,0≤z i ∧ z i≤a i) (W:∀ᵐ i ∂μ,0≤w i ∧ w i≤a i)
    (TOT:(∫ i,a i+x i ∂μ)=1) (BAL:(∫ i,z i ∂μ)=(∫ i,w i ∂μ))
    (D:∀ᵐ i ∂μ,w i<z i→x i≤w i)
    (R:∀ᵐ i ∂μ,z i<w i→w i≤min (a i) (x i))
    (C:0≤c) (H:0≤h):
    (∫ i,localGap (a i) (x i) c h (z i) (w i) ∂μ)≤(3-2*Real.sqrt 2)/8:=by
  by_cases HS:h≤1/2
  · let s (i:Ω):=transferStats (a i) (x i) c h (z i) (w i)
    obtain ⟨MI,XXI,DI,RI,RAI,NNI,PI⟩:=stat_integrable (μ:=μ) a x z w c h AM XM ZM WM AI XI ZI WI
    have GI:Integrable (fun i=>localGap (a i) (x i) c h (z i) (w i)) μ:=
      (genRow_integrable a x w c h AI XI WI).sub (genRow_integrable a x z c h AI XI ZI)
    let g:=∫ i,localGap (a i) (x i) c h (z i) (w i) ∂μ
    let m:=∫ i,(s i).m ∂μ
    let xx:=∫ i,(s i).x ∂μ
    let d:=∫ i,(s i).d ∂μ
    let r:=∫ i,(s i).r0 ∂μ
    let ra:=∫ i,(s i).ra ∂μ
    let nn:=∫ i,(s i).n ∂μ
    let p:=∫ i,(s i).p ∂μ
    have P:∀ᵐ i ∂μ,0≤(s i).m ∧ 0≤(s i).x ∧ 0≤(s i).d ∧ 0≤(s i).r0 ∧ 0≤(s i).ra ∧ 0≤(s i).n ∧
      2*(s i).x+(s i).d≤(s i).m ∧ (s i).m+(s i).n≤a i+x i ∧
      (s i).p-(s i).ra-(s i).r0=z i-w i ∧ (s i).d≤(s i).p ∧
      localGap (a i) (x i) c h (z i) (w i)≤h*(s i).d-h*(s i).ra ∧
      localGap (a i) (x i) c h (z i) (w i)≤(1-2*h)*(s i).x-c*(s i).m ∧
      localGap (a i) (x i) c h (z i) (w i)≤h*(s i).p-h*(s i).ra-(s i).r0+c*(s i).n:=by
      filter_upwards [A,X,Z,W,D,R] with i ai xi zi wi di ri
      exact transferStats_spec _ _ _ _ _ _ ai xi C ⟨H,HS⟩ zi wi di ri
    have MN:0≤m:=integral_nonneg_of_ae (P.mono fun i hi=>hi.1)
    have XX:0≤xx:=integral_nonneg_of_ae (P.mono fun i hi=>hi.2.1)
    have DD:0≤d:=integral_nonneg_of_ae (P.mono fun i hi=>hi.2.2.1)
    have RR:0≤r:=integral_nonneg_of_ae (P.mono fun i hi=>hi.2.2.2.1)
    have NN:0≤nn:=integral_nonneg_of_ae (P.mono fun i hi=>hi.2.2.2.2.2.1)
    have CAP:2*xx+d≤m:=by
      have J:=integral_mono_ae ((XXI.const_mul 2).add DI) MI (P.mono fun i hi=>hi.2.2.2.2.2.2.1)
      simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at J
      rw [integral_add (XXI.const_mul 2) DI,integral_const_mul] at J
      exact J
    have MT:m+nn≤1:=by
      have J:=integral_mono_ae (MI.add NNI) (AI.add XI) (P.mono fun i hi=>hi.2.2.2.2.2.2.2.1)
      simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at J
      rw [integral_add MI NNI] at J
      exact J.trans_eq TOT
    have PB:p-ra-r=0:=by
      have J:=integral_congr_ae (P.mono fun i hi=>hi.2.2.2.2.2.2.2.2.1)
      simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at J
      have E:(∫ i,(s i).p-(s i).ra-(s i).r0 ∂μ)=p-ra-r:=by
        calc
          _ = (∫ i,(s i).p-(s i).ra ∂μ)-(∫ i,(s i).r0 ∂μ) := integral_sub (PI.sub RAI) RI
          _ = _ := by rw [integral_sub PI RAI]
      have L:(∫ i,z i-w i ∂μ)=0:=by rw [integral_sub ZI WI,BAL,sub_self]
      exact E.symm.trans (J.trans L)
    have DP:d≤p:=integral_mono_ae DI PI (P.mono fun i hi=>hi.2.2.2.2.2.2.2.2.2.1)
    have L1:g≤h*d-h*ra:=by
      have J:=integral_mono_ae GI ((DI.const_mul h).sub (RAI.const_mul h)) (P.mono fun i hi=>hi.2.2.2.2.2.2.2.2.2.2.1)
      simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at J
      rw [integral_sub (DI.const_mul h) (RAI.const_mul h),integral_const_mul,integral_const_mul] at J
      exact J
    have L2:g≤(1-2*h)*xx-c*m:=by
      have J:=integral_mono_ae GI ((XXI.const_mul (1-2*h)).sub (MI.const_mul c)) (P.mono fun i hi=>hi.2.2.2.2.2.2.2.2.2.2.2.1)
      simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at J
      rw [integral_sub (XXI.const_mul _) (MI.const_mul _),integral_const_mul,integral_const_mul] at J
      exact J
    have L3:g≤h*p-h*ra-r+c*nn:=by
      have J:=integral_mono_ae GI ((((PI.const_mul h).sub (RAI.const_mul h)).sub RI).add (NNI.const_mul c)) (P.mono fun i hi=>hi.2.2.2.2.2.2.2.2.2.2.2.2)
      simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at J
      have E:(∫ i,h*(s i).p-h*(s i).ra-(s i).r0+c*(s i).n ∂μ)=h*p-h*ra-r+c*nn:=by
        calc
          _ = (∫ i,h*(s i).p-h*(s i).ra-(s i).r0 ∂μ)+(∫ i,c*(s i).n ∂μ) :=
            integral_add (((PI.const_mul h).sub (RAI.const_mul h)).sub RI) (NNI.const_mul c)
          _ = ((∫ i,h*(s i).p-h*(s i).ra ∂μ)-(∫ i,(s i).r0 ∂μ))+(∫ i,c*(s i).n ∂μ) := by
            congr 1
            exact integral_sub ((PI.const_mul h).sub (RAI.const_mul h)) RI
          _ = _ := by rw [integral_sub (PI.const_mul h) (RAI.const_mul h),integral_const_mul,integral_const_mul,integral_const_mul]
      exact J.trans_eq E
    have RAN:0≤ra:=integral_nonneg_of_ae (P.mono fun i hi=>hi.2.2.2.2.1)
    have G0:g≤h*d:=by nlinarith only [L1,mul_nonneg H RAN]
    have G1:g≤h*r:=by
      have E:=mul_le_mul_of_nonneg_left DP H
      nlinarith only [L1,PB,E,congrArg (fun q:ℝ=>h*q) PB]
    have G3:(1-h)*r+g≤c*nn:=by nlinarith only [L3,congrArg (fun q:ℝ=>h*q) PB]
    exact aggregate_algebra g m xx d r nn c h ⟨MN,by linarith⟩ XX DD RR ⟨NN,MT⟩ C ⟨H,HS⟩ CAP G0 G1 L2 G3
  · have U:∀ᵐ i ∂μ,localGap (a i) (x i) c h (z i) (w i)≤0:=by
      filter_upwards [A,X,Z,W,D,R] with i ai xi zi wi di ri
      by_cases L:w i<z i
      · have P:=di L
        have AX:=P.trans (L.le.trans zi.2)
        have CM:=mul_nonneg C (add_nonneg ai xi)
        unfold localGap
        rw [gen_donor _ _ _ _ _ AX,row_ge _ _ _ _ _ P CM]
        have V:(1-h)*x i-h*w i-c*(a i+x i)≤0:=by
          nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show 1-2*h≤0 by linarith) xi,mul_nonneg H (sub_nonneg.mpr P),CM]
        rw [max_eq_left V]
        linarith [gen_nonneg (a i) (x i) c h (z i)]
      · unfold localGap
        linarith [gen_antitone (a i) (x i) c h H (le_of_not_gt L)]
    have B:=integral_nonpos_of_ae U
    have Q:0≤(3-2*Real.sqrt 2)/8:=by
      have E:Real.sqrt 2 ^ 2=2:=Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg (Real.sqrt 2-1)]
    exact B.trans Q

#print axioms integral_transport_upper
end
end DecisionStoppingTiming.DynamicConflict
