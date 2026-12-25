import MathProofs.OrderValueActiveSecondOrder.PriceRigidity
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

def stageDefect (F:ℝ→ℝ)(s:ℝ):ℝ:=F 0+s-F s

theorem stageDefect_scale (hF:StageShape F)(d B c:ℝ)(dp:0<d)(dc:d≤c)(cb:c≤B)(Bd:B≤3*d):
    stageDefect F B≤3*stageDefect F c:=by
  have cp:0<c:=dp.trans_le dc
  have I:=hF.put c B cp.le cb
  have H:0≤stageDefect F c:=by unfold stageDefect;linarith only [hF.upper c cp.le]
  have K:c*stageDefect F B≤B*stageDefect F c:=by unfold stageDefect;linarith only [I]
  have T:B≤3*c:=by linarith only [dc,Bd]
  have V:=K.trans (mul_le_mul_of_nonneg_right T H)
  apply (mul_le_mul_left cp).mp
  nlinarith only [V]

/-- The nonuniform surplus, above the common stage level at the mean,
is more costly than a uniform mean surplus. In the near-sharp regime
B ≤ 3d this yields the exact 5/2 base-excess coefficient. -/
theorem high_surplus_budget (hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i))
    (lip:∀ a b:ℝ,a≤b → F b≤F a+(b-a)):
    let d:=xAvg F B c U
    let e:=base F B-5/2*d
    let b0:=max 0 (F (F 0)-B)
    let Y:=average (fun i=>max 0 (surplus F B (c i)-b0)) U
    0<d → B≤3*d → 5/2*Y≤e ∧ 3/2*b0≤e:=by
  dsimp only
  intro dp Bd
  let d:=xAvg F B c U
  let e:=base F B-5/2*d
  let b0:=max 0 (F (F 0)-B)
  let Y:=average (fun i=>max 0 (surplus F B (c i)-b0)) U
  have rigid:=active_price_rigidity hF muB bounds hne active
  have clo:∀ i∈U,d≤(c i:ℝ):=rigid.2.2.2.2.2.2.2.2.2.2.1
  have yn:∀ i∈U,0≤surplus F B (c i):=fun i hi=>sub_nonneg.mpr (active i hi)
  have point (i:α)(hi:i∈U):
      5/2*max 0 (surplus F B (c i)-b0)≤base F B-5/2*deficit F B (c i) ∧
      3/2*b0≤base F B-5/2*deficit F B (c i):=by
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
    have Z:=stageDefect_scale hF d B z dp (clo i hi) (bounds i hi) Bd
    have Id:base F B-5/2*deficit F B z=3/2*(y+h+stageDefect F z)+u-stageDefect F B/2:=by
      dsimp [base,deficit,y,surplus,stageDefect,h,u,μ]
      rcases le_total z (F 0) with I|I
      · rw [max_eq_right I,max_eq_right (sub_nonneg.mpr I),max_eq_left (sub_nonpos.mpr I)];ring
      · rw [max_eq_left I,max_eq_left (sub_nonpos.mpr I),max_eq_right (sub_nonneg.mpr I)];ring
    constructor
    · change 5/2*Y0≤base F B-5/2*deficit F B z
      rw [Id];linarith only [Yy,Yu,h0,Z]
    · change 3/2*b0≤base F B-5/2*deficit F B z
      rw [Id];linarith only [bY,u0,Z]
  have Np:0<(U.card:ℝ):=by exact_mod_cast card_pos.mpr hne
  have Id:(∑ i∈U,(base F B-5/2*deficit F B (c i)))=(U.card:ℝ)*e:=by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    dsimp [e,d,xAvg,average]
    field_simp [Np.ne'];ring
  have L:=sum_le_sum (fun i hi=>(point i hi).1)
  have Q:=sum_le_sum (fun i hi=>(point i hi).2)
  rw [←mul_sum,Id] at L
  rw [sum_const,nsmul_eq_mul,Id] at Q
  refine ⟨?_,?_⟩
  · change 5/2*Y≤e
    apply (mul_le_mul_right Np).mp
    have E:5/2*Y*(U.card:ℝ)=5/2*∑ i∈U,max 0 (surplus F B (c i)-b0):=by dsimp [Y,average];field_simp;ring
    rw [E];simpa only [mul_comm (U.card:ℝ) e] using L
  · exact (mul_le_mul_left Np).mp Q

#print axioms stageDefect_scale
#print axioms high_surplus_budget
end
end HeterogeneousSure
end OrderValue
