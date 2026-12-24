import MathProofs.OrderValueActiveSecondOrder.ThirdOrderHighSurplus
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
/-- The nonuniform surplus, above the common stage level at the mean,
is more costly than a uniform mean surplus. In the near-sharp regime
B ≤ 5d/2 this retains both the common surplus and a truncated-moment cost. -/
theorem joint_untruncated_surplus_budget (hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i))
    (lip:∀ a b:ℝ,a≤b → F b≤F a+(b-a)):
    let d:=xAvg F B c U
    let e:=base F B-5/2*d
    let b0:=max 0 (F (F 0)-B)
    let Y:=average (fun i=>max 0 (surplus F B (c i)-b0)) U
    let J:=average (fun i=>max 0 ((c i:ℝ)-F 0)) U
    0<d → B≤5/2*d → 3/2*Y+J+3/2*b0+stageDefect F d/4≤e:=by
  dsimp only
  intro dp Bd
  let d:=xAvg F B c U
  let e:=base F B-5/2*d
  let b0:=max 0 (F (F 0)-B)
  let Y:=average (fun i=>max 0 (surplus F B (c i)-b0)) U
  let J:=average (fun i=>max 0 ((c i:ℝ)-F 0)) U
  have rigid:=active_price_rigidity hF muB bounds hne active
  have clo:∀ i∈U,d≤(c i:ℝ):=rigid.2.2.2.2.2.2.2.2.2.2.1
  have yn:∀ i∈U,0≤surplus F B (c i):=fun i hi=>sub_nonneg.mpr (active i hi)
  have point (i:α)(hi:i∈U):
      3/2*max 0 (surplus F B (c i)-b0)+max 0 ((c i:ℝ)-F 0)+3/2*b0+stageDefect F d/4≤base F B-5/2*deficit F B (c i):=by
    let z:ℝ:=(c i:ℝ)
    let μ:ℝ:=F 0
    let h:ℝ:=max 0 (μ-z)
    let u:ℝ:=max 0 (z-μ)
    let y:ℝ:=surplus F B z
    let Y0:ℝ:=max 0 (y-b0)
    have h0:0≤h:=le_max_left _ _
    have u0:0≤u:=le_max_left _ _
    have y0:0≤y:=yn i hi
    have B0:0≤b0:=le_max_left _ _
    have Yy:Y0≤y:=max_le y0 (by linarith)
    have Yu:Y0≤u:=by
      apply max_le u0
      by_cases Z:z≤μ
      · have J:F z≤F μ:=hF.mono Z
        have K:F μ-B≤b0:=le_max_right _ _
        dsimp [y,surplus];linarith
      · have J:=lip μ z (le_of_not_ge Z)
        have K:F μ-B≤b0:=le_max_right _ _
        have U1:z-μ≤u:=le_max_right _ _
        dsimp [y,surplus];linarith only [J,K,U1]
    have bY:b0≤y+h:=by
      apply max_le (by positivity)
      by_cases Z:z≤μ
      · have J:=lip z μ Z
        have K:μ-z≤h:=le_max_right _ _
        dsimp [y,surplus];linarith only [J,K]
      · have J:F μ≤F z:=hF.mono (le_of_not_ge Z)
        dsimp [y,surplus];linarith only [J,h0]
    have dM:stageDefect F d≤stageDefect F z:=by
      unfold stageDefect
      have I:=lip d z (clo i hi)
      linarith
    have cp:0<z:=dp.trans_le (clo i hi)
    have H:0≤stageDefect F z:=by unfold stageDefect;linarith only [hF.upper z cp.le]
    have K:=hF.put z B cp.le (bounds i hi)
    have K0:z*stageDefect F B≤B*stageDefect F z:=by unfold stageDefect;linarith only [K]
    have T:B≤5/2*z:=by linarith only [clo i hi,Bd]
    have Z0:=K0.trans (mul_le_mul_of_nonneg_right T H)
    have Z:stageDefect F B≤5/2*stageDefect F z:=by
      apply (mul_le_mul_left cp).mp
      nlinarith only [Z0]
    have Base:b0≤y+h-Y0:=by
      by_cases L:b0≤y
      · dsimp [Y0];rw [max_eq_right (sub_nonneg.mpr L)];linarith only [h0]
      · dsimp [Y0];rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge L))];linarith only [bY]
    have Id:base F B-5/2*deficit F B z=3/2*(y+h+stageDefect F z)+u-stageDefect F B/2:=by
      dsimp [base,deficit,y,surplus,stageDefect,h,u,μ]
      rcases le_total z (F 0) with I|I
      · rw [max_eq_right I,max_eq_right (sub_nonneg.mpr I),max_eq_left (sub_nonpos.mpr I)];ring
      · rw [max_eq_left I,max_eq_left (sub_nonpos.mpr I),max_eq_right (sub_nonneg.mpr I)];ring
    change 3/2*Y0+u+3/2*b0+stageDefect F d/4≤base F B-5/2*deficit F B z
    rw [Id];linarith only [Base,Yu,dM,Z]
  have Np:0<(U.card:ℝ):=by exact_mod_cast card_pos.mpr hne
  have Id:(∑ i∈U,(base F B-5/2*deficit F B (c i)))=(U.card:ℝ)*e:=by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    dsimp [e,d,xAvg,average]
    field_simp [Np.ne'];ring
  have L:=sum_le_sum (fun i hi=>point i hi)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,Id] at L
  change 3/2*Y+J+3/2*b0+stageDefect F d/4≤e
  apply (mul_le_mul_right Np).mp
  have E:3/2*Y*(U.card:ℝ)=3/2*∑ i∈U,max 0 (surplus F B (c i)-b0):=by dsimp [Y,average];field_simp;ring
  have EJ:J*(U.card:ℝ)=∑ i∈U,max 0 ((c i:ℝ)-F 0):=by dsimp [J,average];field_simp
  nlinarith only [L,E,EJ]

#print axioms joint_untruncated_surplus_budget
end
end HeterogeneousSure
end OrderValue
