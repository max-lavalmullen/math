import MathProofs.OrderValueActiveSecondOrder.RankProfile
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- Small excess of the base price over 5/2 times average deficit forces
all lower amounts into an L1 neighborhood of the mean and forces the
highest sure amount and stage at it to their normalized extremal values. -/
theorem active_price_rigidity (hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i)):
    let x:=xAvg F B c U
    let e:=base F B-5/2*x
    0≤e ∧ 0≤x ∧ x≤F 0 ∧ F 0≤x+2*e ∧
      2*x≤B ∧ B≤2*x+2*e ∧ 3*x≤F B ∧ F B≤3*x+2*e ∧
      0≤yAvg F B c U ∧ yAvg F B c U≤2*e/3 ∧
      (∀ i∈U,x≤(c i:ℝ)) ∧ average (fun i=>|(c i:ℝ)-F 0|) U≤4*e:=by
  dsimp only
  let x:=xAvg F B c U
  let e:=base F B-5/2*x
  obtain ⟨xn,yn,L,C⟩:=active_average_bounds hF muB bounds U Subset.rfl hne active
  change 0≤x at xn
  change 2*x+yAvg F B c U≤B at L
  change 3*x+2*yAvg F B c U≤F B at C
  have en:0≤e:=by unfold e base;linarith only [L,C,yn]
  have EB:B≤2*x+2*e:=by unfold e base;linarith only [C,yn]
  have EC:F B≤3*x+2*e:=by unfold e base;linarith only [L,yn]
  have EY:yAvg F B c U≤2*e/3:=by unfold e base;linarith only [L,C]
  have xmu:x≤F 0:=by
    apply average_le _ _ hne _
    intro i hi
    have H:=hF.upper (c i:ℝ) (NNReal.coe_nonneg _)
    have A:=active i hi
    unfold deficit
    linarith only [H,A,le_max_left (c i:ℝ) (F 0)]
  have xBmu:x≤B-F 0:=by
    apply average_le _ _ hne _
    intro i hi
    unfold deficit
    linarith only [le_max_right (c i:ℝ) (F 0)]
  have c_lo:∀ i∈U,x≤(c i:ℝ):=by
    intro i hi
    have H:=hF.upper (c i:ℝ) (NNReal.coe_nonneg _)
    linarith only [H,active i hi,xBmu]
  have mpos:0<(U.card:ℝ):=by exact_mod_cast card_pos.mpr hne
  have max_avg:average (fun i=>max (c i:ℝ) (F 0)) U=B-x:=by
    have H:x=(∑ i∈U,(B-max (c i:ℝ) (F 0)))/(U.card:ℝ):=rfl
    rw [sum_sub_distrib] at H
    simp only [sum_const,nsmul_eq_mul] at H
    unfold average
    field_simp at H ⊢
    linarith only [H]
  have A:average (fun i=>|(c i:ℝ)-F 0|) U≤B-x-x+(F 0-x):=by
    have H:(∑ i∈U,|(c i:ℝ)-F 0|)≤∑ i∈U,(max (c i:ℝ) (F 0)-x+(F 0-x)):=by
      apply sum_le_sum
      intro i hi
      have H1:|(c i:ℝ)-F 0|≤(c i:ℝ)-x+(F 0-x):=by
        rw [abs_le]
        exact ⟨by linarith only [c_lo i hi],by linarith only [xmu]⟩
      linarith only [H1,le_max_left (c i:ℝ) (F 0)]
    unfold average
    apply (div_le_iff₀ mpos).mpr
    rw [sum_add_distrib,sum_sub_distrib] at H
    simp only [sum_const,nsmul_eq_mul] at H
    unfold average at max_avg
    have E: (∑ i∈U,max (c i:ℝ) (F 0))=(B-x)*(U.card:ℝ):=(div_eq_iff mpos.ne').mp max_avg
    rw [E] at H
    nlinarith only [H]
  have mu_hi:F 0≤x+2*e:=by linarith only [xBmu,EB]
  change 0≤e ∧ 0≤x ∧ x≤F 0 ∧ F 0≤x+2*e ∧ 2*x≤B ∧ B≤2*x+2*e ∧ 3*x≤F B ∧ F B≤3*x+2*e ∧ _
  have AL:average (fun i=>|(c i:ℝ)-F 0|) U≤4*e:=by linarith only [A,EB,mu_hi]
  exact ⟨en,xn,xmu,mu_hi,by linarith only [L,yn],EB,by linarith only [C,yn],EC,yn,EY,c_lo,AL⟩

/-- A positive scaled loss controls the base-price excess before the
second-order expansion is even invoked. -/
theorem active_excess_from_loss (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i))
    (Rpos:0<M.RB U)(l:ℝ)(lp:0<l)(loss:l≤(U.card:ℝ)*(1-M.HB U/M.RB U)):
    let x:=xAvg F B c U
    let e:=base F B-5/2*x
    let m:ℝ:=U.card
    0<x ∧ e≤x*(m^2/(((m+1)*(m+2))*l)-5/2):=by
  dsimp only
  let x:=xAvg F B c U
  let m:ℝ:=U.card
  let N:ℝ:=(m+1)*(m+2)
  have mp:0<m:=by dsimp [m];exact_mod_cast card_pos.mpr hne
  have Np:0<N:=by dsimp [N];positivity
  have D:=averaged_D_sum M hF muB bounds U.card le_rfl
  rw [subsetAvg_full] at D
  unfold subsetD at D
  change N*(M.RB U-M.HB U)=_ at D
  have G:N*(M.RB U-M.HB U)≤m*x:=by
    rw [D]
    calc
      _≤∑ j∈range U.card,x:=sum_le_sum (fun j hj=>averaged_G_le_x M hF muB active (j+1) (by omega) (by have J:=mem_range.mp hj;omega))
      _=_:=by simp [m,nsmul_eq_mul]
  have ratio:m*(1-M.HB U/M.RB U)=m*((N*(M.RB U-M.HB U))/(N*M.RB U)):=by field_simp;ring
  change l≤m*(1-M.HB U/M.RB U) at loss
  rw [ratio] at loss
  have L:l*(N*M.RB U)≤m*(N*(M.RB U-M.HB U)):=by
    apply (le_div_iff₀ (show 0<N*M.RB U by positivity)).mp
    calc
      _≤m*((N*(M.RB U-M.HB U))/(N*M.RB U)):=loss
      _=_:=by ring
  have V:=mul_le_mul_of_nonneg_left G mp.le
  have xp:0<x:=by
    by_contra! h
    have H: m*m*x≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    have I:0<l*(N*M.RB U):=by positivity
    nlinarith only [L,V,H,I]
  have E:=averaged_E_sum M muB U.card le_rfl
  rw [subsetAvg_full] at E
  unfold subsetE at E
  change N*(M.RB U-base F B)=_ at E
  have enon:0≤∑ j∈range U.card,subsetAvg U (j+1) (subsetV M):=by
    apply sum_nonneg
    intro j hj
    exact averaged_V_nonneg_rank M (j+1)
  have Rbase:base F B≤M.RB U:=by
    have H:0≤N*(M.RB U-base F B):=E.symm ▸ enon
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H Np)
  have RC:l*N*base F B≤l*N*M.RB U:=mul_le_mul_of_nonneg_left Rbase (by positivity)
  have J:base F B≤m^2*x/(N*l):=by
    apply (le_div_iff₀ (show 0<N*l by positivity)).mpr
    nlinarith only [RC,L,V]
  refine ⟨xp,?_⟩
  change base F B-5/2*x≤x*(m^2/(N*l)-5/2)
  have I:m^2*x/(N*l)=x*(m^2/(N*l)):=by ring
  rw [I] at J
  linarith only [J]

/-- The gap to the affine stop-loss stage at the mean is controlled by the
same base excess. This identifies escaped first-moment behavior, not
merely a numerical optimizer of deterministic offers. -/
theorem active_stage_rigidity (hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i))
    (lip:∀ a b:ℝ,a≤b → F b≤F a+(b-a)):
    let x:=xAvg F B c U
    let e:=base F B-5/2*x
    2*x≤F x ∧ F 0+x-F x≤2*e ∧ 2*F 0-F (F 0)≤4*e:=by
  dsimp only
  let x:=xAvg F B c U
  let e:=base F B-5/2*x
  obtain ⟨en,xn,xmu,muhi,_,_,_,_,_,_,clo,_⟩:=active_price_rigidity hF muB bounds hne active
  change x≤F 0 at xmu
  change F 0≤x+2*e at muhi
  change ∀ i∈U,x≤(c i:ℝ) at clo
  have mpos:0<(U.card:ℝ):=by exact_mod_cast card_pos.mpr hne
  have max_avg:(∑ i∈U,max (c i:ℝ) (F 0))=(B-x)*(U.card:ℝ):=by
    have H:x=(∑ i∈U,(B-max (c i:ℝ) (F 0)))/(U.card:ℝ):=rfl
    rw [sum_sub_distrib] at H
    simp only [sum_const,nsmul_eq_mul] at H
    have J: x*(U.card:ℝ)=(U.card:ℝ)*B-∑ i∈U,max (c i:ℝ) (F 0):=(eq_div_iff mpos.ne').mp H
    linarith only [J]
  have W:(∑ i∈U,(B-F x))≤∑ i∈U,(max (c i:ℝ) (F 0)-x):=by
    apply sum_le_sum
    intro i hi
    have H:=lip x (c i:ℝ) (clo i hi)
    linarith only [H,active i hi,le_max_left (c i:ℝ) (F 0)]
  rw [sum_sub_distrib,sum_sub_distrib,max_avg] at W
  simp only [sum_const,nsmul_eq_mul] at W
  have L:2*x≤F x:=by
    by_contra! h
    have I:=mul_lt_mul_of_pos_left h mpos
    nlinarith only [W,I]
  have J:=hF.mono xmu
  change 2*x≤F x ∧ F 0+x-F x≤2*e ∧ 2*F 0-F (F 0)≤4*e
  exact ⟨L,by linarith only [L,muhi],by linarith only [L,J,muhi]⟩

#print axioms active_stage_rigidity
#print axioms active_price_rigidity
#print axioms active_excess_from_loss
end
end HeterogeneousSure
end OrderValue
