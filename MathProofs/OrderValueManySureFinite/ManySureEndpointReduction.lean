import MathProofs.OrderValueManySureFinite.ManySureBreakpoints
namespace ManySure
open Finset Set
open scoped BigOperators
noncomputable section

def qLoss (m r : ℕ) (x y : ℝ) := lossEnv m x y (hinge r x y) (hinge r y x)

theorem unit_feasible (r : ℕ) (x y : ℝ) (hx0 : 0≤x) (hx1 : x<1) (hy0 : 0≤y) (hy1 : y<1) :
  feasible x y (hinge r x y) (hinge r y x) := by
  have A:=hinge_bounds r x y hx0 hx1.le hy0
  have B:=hinge_bounds r y x hy0 hy1.le hx0
  exact ⟨A.1,A.2.1,hx1,B.1,B.2.1,hy1,A.2.2,B.2.2⟩

theorem segment_ratio (m r : ℕ) (u v t y : ℝ)
    (hu : 0≤u) (huv : u≤v) (hv : v≤y) (hy1 : y<1) (ht0 : 0≤t) (ht1 : t≤1)
    (regime : (∃ l≤r,u=bp l y ∧ v=bp (l+1) y) ∨ (bp (r+1) y≤u)) :
    qLoss m r ((1-t)*u+t*v) y≤max (qLoss m r u y) (qLoss m r v y) := by
  let x:=(1-t)*u+t*v
  let a (z : ℝ):=hinge r z y
  let b (z : ℝ):=hinge r y z
  change qLoss m r x y≤_
  have hx1 : u≤x := by dsimp [x];nlinarith [mul_nonneg ht0 (sub_nonneg.mpr huv)]
  have hx2 : x≤v := by dsimp [x];nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr huv)]
  have hy0:=hu.trans (huv.trans hv)
  have Fx:=unit_feasible r x y (hu.trans hx1) (lt_of_le_of_lt (hx2.trans hv) hy1) hy0 hy1
  have Fu:=unit_feasible r u y hu (lt_of_le_of_lt (huv.trans hv) hy1) hy0 hy1
  have Fv:=unit_feasible r v y (hu.trans huv) (lt_of_le_of_lt hv hy1) hy0 hy1
  have I:=hinge_interp_segment m r u v t y hu huv hv hy1.le ht0 ht1 regime
  change a x=(1-t)*a u+t*a v ∧ b x=(1-t)*b u+t*b v ∧
    (∀ j, max 0 (hingeRaw j x y-a x) =
      (1-t)*max 0 (hingeRaw j u y-a u)+t*max 0 (hingeRaw j v y-a v)) ∧
    (∀ j, max 0 (hingeRaw j y x-b x) =
      (1-t)*max 0 (hingeRaw j y u-b u)+t*max 0 (hingeRaw j y v-b v)) at I
  rcases I with ⟨ai,bi,A,B⟩
  let P (z : ℝ) (j : ℕ):=weight j*(max 0 (hingeRaw j z y-a z)+max 0 (hingeRaw j y z-b z))
  have PI : (∑ j∈range m,P x j)=(1-t)*(∑ j∈range m,P u j)+t*(∑ j∈range m,P v j) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    unfold P
    rw [A j,B j]
    ring
  have NI : num m x y (a x) (b x)=(1-t)*num m u y (a u) (b u)+t*num m v y (a v) (b v) := by
    unfold num
    change (m:ℝ)*(x+y-a x-b x)-(∑ j∈range m,P x j) =
       (1-t)*((m:ℝ)*(u+y-a u-b u)-(∑ j∈range m,P u j))+t*((m:ℝ)*(v+y-a v-b v)-(∑ j∈range m,P v j))
    rw [PI,ai,bi]
    dsimp [x];ring
  have DI : denom m x y (a x) (b x)=(1-t)*denom m u y (a u) (b u)+t*denom m v y (a v) (b v) := by
    unfold denom;rw [ai,bi];dsimp [x];ring
  let M := max (qLoss m r u y) (qLoss m r v y)
  have U : qLoss m r u y≤M:=le_max_left _ _
  have V : qLoss m r v y≤M:=le_max_right _ _
  change lossEnv m u y (a u) (b u)≤M at U
  change lossEnv m v y (a v) (b v)≤M at V
  rw [env_ratio m u y (a u) (b u) Fu] at U
  rw [env_ratio m v y (a v) (b v) Fv] at V
  have U':= (div_le_iff₀ (denom_pos m u y (a u) (b u) Fu)).1 U
  have V':= (div_le_iff₀ (denom_pos m v y (a v) (b v) Fv)).1 V
  change lossEnv m x y (a x) (b x)≤M
  rw [env_ratio m x y (a x) (b x) Fx]
  apply (div_le_iff₀ (denom_pos m x y (a x) (b x) Fx)).2
  rw [NI,DI]
  have S:=add_le_add (mul_le_mul_of_nonneg_left U' (sub_nonneg.mpr ht1)) (mul_le_mul_of_nonneg_left V' ht0)
  nlinarith only [S]

theorem segment_ratio_of_bounds (m r : ℕ) (u v x y : ℝ)
    (hu : 0≤u) (huv : u≤x) (hxv : x≤v) (hv : v≤y) (hy1 : y<1)
    (regime : (∃ l≤r,u=bp l y ∧ v=bp (l+1) y) ∨ (bp (r+1) y≤u)) :
    qLoss m r x y≤max (qLoss m r u y) (qLoss m r v y) := by
  by_cases h : u=v
  · have eq : x=u := le_antisymm (h ▸ hxv) huv
    rw [eq];exact le_max_left _ _
  · have hp : 0<v-u:=sub_pos.mpr (lt_of_le_of_ne (huv.trans hxv) h)
    let t:=(x-u)/(v-u)
    have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr huv) hp.le
    have ht1 : t≤1 := (div_le_iff₀ hp).2 (by linarith)
    have E : (1-t)*u+t*v=x := by dsimp [t];field_simp [hp.ne'];ring
    rw [←E]
    exact segment_ratio m r u v t y hu (huv.trans hxv) hv hy1 ht0 ht1 regime

theorem endpoint_at_fixed_y (m r : ℕ) (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy1 : y<1) :
    ∃ z, (z=y ∨ ∃ l≤r+1,z=bp l y) ∧ qLoss m r x y≤qLoss m r z y := by
  have hy0:=hx.trans hxy
  rcases le_total x (bp (r+1) y) with h|h
  · obtain ⟨l,hl,ha,hb⟩:=exists_interval r x y hx hy0 h
    let u:=bp l y;let v:=bp (l+1) y
    have E:=segment_ratio_of_bounds m r u v x y (bp_nonneg l y hy0) ha hb (bp_le_y (l+1) y hy0) hy1 (Or.inl ⟨l,hl,rfl,rfl⟩)
    rcases le_total (qLoss m r u y) (qLoss m r v y) with H|H
    · exact ⟨v,Or.inr ⟨l+1,Nat.succ_le_succ hl,rfl⟩,by simpa only [max_eq_right H] using E⟩
    · exact ⟨u,Or.inr ⟨l,hl.trans (Nat.le_succ r),rfl⟩,by simpa only [max_eq_left H] using E⟩
  · let u:=bp (r+1) y
    have E:=segment_ratio_of_bounds m r u y x y (bp_nonneg (r+1) y hy0) h hxy le_rfl hy1 (Or.inr le_rfl)
    rcases le_total (qLoss m r u y) (qLoss m r y y) with H|H
    · exact ⟨y,Or.inl rfl,by simpa only [max_eq_right H] using E⟩
    · exact ⟨u,Or.inr ⟨r+1,le_rfl,rfl⟩,by simpa only [max_eq_left H] using E⟩

theorem loss_env_symm (m : ℕ) (x y ka kb : ℝ) :
    lossEnv m x y ka kb=lossEnv m y x kb ka := by
  unfold lossEnv hidden revealed hn rn
  have H : (∑ j∈range m,weight j*(env x ka (cutoff j y)+env y kb (cutoff j x))) =
       ∑ j∈range m,weight j*(env y kb (cutoff j x)+env x ka (cutoff j y)) := by
    apply sum_congr rfl
    intro j hj
    rw [add_comm]
  rw [H]
  ring_nf

theorem feasible_swap (x y ka kb : ℝ) (H : feasible x y ka kb) : feasible y x kb ka := by
  rcases H with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  exact ⟨b0,by',y1,a0,ax,x1,hb,ha⟩

def endpointLosses (m : ℕ) : Set ℝ := {v | ∃ r<m,∃ y z,0≤y ∧ y<1 ∧
    (z=y ∨ ∃ l≤r+1,z=bp l y) ∧ v=qLoss m r z y}

theorem endpointLosses_nonempty (m : ℕ) (hm : 0<m) : (endpointLosses m).Nonempty :=
    ⟨qLoss m 0 0 0,0,hm,0,0,by norm_num,by norm_num,Or.inl rfl,rfl⟩

theorem endpoint_z_bounds (r : ℕ) (y z : ℝ) (hy : 0≤y) (H : z=y ∨ ∃ l≤r+1,z=bp l y) :
    0≤z ∧ z≤y := by
  rcases H with rfl|⟨l,hl,rfl⟩
  · exact ⟨hy,le_rfl⟩
  · exact ⟨bp_nonneg l y hy,bp_le_y l y hy⟩

theorem endpointLosses_bdd (m : ℕ) : BddAbove (endpointLosses m) := by
  refine ⟨lossSup m,?_⟩
  rintro v ⟨r,hr,y,z,hy0,hy1,hz,rfl⟩
  have B:=endpoint_z_bounds r y z hy0 hz
  have F:=unit_feasible r z y B.1 (lt_of_le_of_lt B.2 hy1) hy0 hy1
  rcases F with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  exact sup_ge_env m z y _ _ x1 y1 a0 b0 ax by' ha hb

theorem zero_qloss (m r : ℕ) : qLoss m r 0 0=0 := by
  have H : hinge r 0 0=0 := by simp [hinge,hingeRaw]
  unfold qLoss
  rw [H,env_ratio m 0 0 0 0 (by norm_num [feasible,raw])]
  simp [num,hingeRaw]

theorem sorted_env_le_endpoint_sup (m : ℕ) (hm : 0<m) (x y ka kb : ℝ)
    (H : feasible x y ka kb) (hxy : x≤y) :
    lossEnv m x y ka kb≤sSup (endpointLosses m) := by
  by_cases hL : 0≤lossEnv m x y ka kb
  · obtain ⟨r,hr,hrL⟩:=loss_common_quantile m hm x y ka kb H hL
    have x0:=H.1.trans H.2.1
    have y0:=H.2.2.2.1.trans H.2.2.2.2.1
    obtain ⟨z,hz,hzL⟩:=endpoint_at_fixed_y m r x y x0 hxy H.2.2.2.2.2.1
    exact hrL.trans (hzL.trans (le_csSup (endpointLosses_bdd m) ⟨r,hr,y,z,y0,H.2.2.2.2.2.1,hz,rfl⟩))
  · have Z : 0∈endpointLosses m := ⟨0,hm,0,0,by norm_num,by norm_num,Or.inl rfl,(zero_qloss m 0).symm⟩
    exact (le_of_not_ge hL).trans (le_csSup (endpointLosses_bdd m) Z)

theorem exact_endpoint_sup (m : ℕ) (hm : 0<m) : lossSup m=sSup (endpointLosses m) := by
  apply le_antisymm
  · rw [exact_env_sup m]
    apply csSup_le (envLosses_nonempty m)
    rintro v ⟨x,y,ka,kb,H,rfl⟩
    rcases le_total x y with h|h
    · exact sorted_env_le_endpoint_sup m hm x y ka kb H h
    · rw [loss_env_symm]
      exact sorted_env_le_endpoint_sup m hm y x kb ka (feasible_swap x y ka kb H) h
  · apply csSup_le (endpointLosses_nonempty m hm)
    rintro v ⟨r,hr,y,z,hy0,hy1,hz,rfl⟩
    have B:=endpoint_z_bounds r y z hy0 hz
    have F:=unit_feasible r z y B.1 (lt_of_le_of_lt B.2 hy1) hy0 hy1
    rcases F with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
    exact sup_ge_env m z y _ _ x1 y1 a0 b0 ax by' ha hb

#print axioms exact_endpoint_sup
#print axioms endpoint_at_fixed_y
end
end ManySure
