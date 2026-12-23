import MathProofs.OrderValueManySureFinite.ManySureQuantile
namespace ManySure
open scoped BigOperators
open Finset
noncomputable section

def denom (m : ℕ) (x y ka kb : ℝ) :=
  2+x+y+(m:ℝ)/2*(2+x+y+ka+kb)
def num (m : ℕ) (x y ka kb : ℝ) :=
  (m:ℝ)*(x+y-ka-kb)-∑ j∈range m,weight j*(max 0 (hingeRaw j x y-ka)+max 0 (hingeRaw j y x-kb))

theorem denom_pos (m : ℕ) (x y ka kb : ℝ) (H : feasible x y ka kb) :
    0<denom m x y ka kb := by
  rcases H with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  have x0:=a0.trans ax
  have y0:=b0.trans by'
  unfold denom; positivity

theorem env_ratio (m : ℕ) (x y ka kb : ℝ) (H : feasible x y ka kb) :
    lossEnv m x y ka kb=num m x y ka kb/denom m x y ka kb := by
  have dp:=denom_pos m x y ka kb H
  rcases H with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  have R : rn m (env x ka) (env y kb) x y=denom m x y ka kb := by
    unfold rn denom
    rw [env_last x y ka ha,env_last y x kb hb]
    ring
  have N : ((m:ℝ)+1)*rn m (env x ka) (env y kb) x y-hn m (env x ka) (env y kb) x y=num m x y ka kb := by
    rw [loss_identity m x y ka kb ha hb]
    unfold num; congr 1
    apply sum_congr rfl
    intro j hj
    exact err_hinges j x y ka kb ha hb
  have hr : 0<rn m (env x ka) (env y kb) x y := R.symm ▸ dp
  unfold lossEnv hidden revealed
  rw [←R,←N]
  field_simp [hr.ne',show (m:ℝ)+1≠0 by positivity,show (m:ℝ)+2≠0 by positivity]
  <;> ring

theorem exists_quantile (m : ℕ) (hm : 0<m) (p : ℝ)
    (hp0 : 0≤p) (hp : p≤∑ j∈range m,weight j) :
    ∃ r<m, (∑ j∈range r,weight j)≤p ∧ p≤∑ j∈range (r+1),weight j := by
  have E : ∃ r : ℕ,p≤∑ j∈range (r+1),weight j := by
    refine ⟨m-1,?_⟩
    rw [Nat.sub_add_cancel hm];exact hp
  let r:=Nat.find E
  have hR : p≤∑ j∈range (r+1),weight j := Nat.find_spec E
  have hr : r<m := by
    have H : r≤m-1 := Nat.find_min' E (by rw [Nat.sub_add_cancel hm];exact hp)
    omega
  refine ⟨r,hr,?_,hR⟩
  by_cases hz : r=0
  · simpa [hz] using hp0
  · have H : r-1<r := by omega
    have H' := Nat.find_min E H
    have E' : r-1+1=r := by omega
    rw [E'] at H'
    exact (lt_of_not_ge H').le

theorem feasible_hinges (x y ka kb : ℝ) (H : feasible x y ka kb) (r : ℕ) :
    feasible x y (hinge r x y) (hinge r y x) := by
  rcases H with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  have A:=hinge_bounds r x y (a0.trans ax) x1.le (b0.trans by')
  have B:=hinge_bounds r y x (b0.trans by') y1.le (a0.trans ax)
  exact ⟨A.1,A.2.1,x1,B.1,B.2.1,y1,A.2.2,B.2.2⟩

theorem quantile_ratio_improve (m : ℕ) (x y ka kb : ℝ) (H : feasible x y ka kb) (r : ℕ) (hr : r<m)
    (hp1 : (∑ j∈range r,weight j)≤(m:ℝ)+lossEnv m x y ka kb*(m:ℝ)/2)
    (hp2 : (m:ℝ)+lossEnv m x y ka kb*(m:ℝ)/2≤∑ j∈range (r+1),weight j) :
    lossEnv m x y ka kb≤lossEnv m x y (hinge r x y) (hinge r y x) := by
  let lam:=lossEnv m x y ka kb
  let p:=(m:ℝ)+lam*(m:ℝ)/2
  let a:=hinge r x y
  let b:=hinge r y x
  have F : feasible x y a b:=feasible_hinges x y ka kb H r
  have q1 : Antitone (fun j=>hingeRaw j x y):=hingeRaw_antitone x y H.2.2.1.le (H.2.2.2.1.trans H.2.2.2.2.1)
  have q2 : Antitone (fun j=>hingeRaw j y x):=hingeRaw_antitone y x H.2.2.2.2.2.1.le (H.1.trans H.2.1)
  have A:=quantile_minimizes _ q1 m r hr p ka H.1 hp1 hp2
  have B:=quantile_minimizes _ q2 m r hr p kb H.2.2.2.1 hp1 hp2
  change penalty (fun j=>hingeRaw j x y) m p a≤penalty (fun j=>hingeRaw j x y) m p ka at A
  change penalty (fun j=>hingeRaw j y x) m p b≤penalty (fun j=>hingeRaw j y x) m p kb at B
  have L (u v : ℝ) : num m x y u v-lam*denom m x y u v =
      (m:ℝ)*(x+y)-lam*(2+x+y+(m:ℝ)/2*(2+x+y))-
        (penalty (fun j=>hingeRaw j x y) m p u+penalty (fun j=>hingeRaw j y x) m p v) := by
    unfold num denom penalty p
    simp only [mul_add,sum_add_distrib]
    ring
  have Z : num m x y ka kb-lam*denom m x y ka kb=0 := by
    unfold lam
    rw [env_ratio m x y ka kb H]
    field_simp [(denom_pos m x y ka kb H).ne']
    <;> ring
  have Hnew : 0≤num m x y a b-lam*denom m x y a b := by
    rw [L] at Z ⊢
    linarith only [A,B,Z]
  change lam≤lossEnv m x y a b
  rw [env_ratio m x y a b F]
  exact (le_div_iff₀ (denom_pos m x y a b F)).2 (by linarith)

theorem loss_common_quantile (m : ℕ) (hm : 0<m) (x y ka kb : ℝ) (H : feasible x y ka kb)
    (hL : 0≤lossEnv m x y ka kb) :
    ∃ r<m, lossEnv m x y ka kb≤lossEnv m x y (hinge r x y) (hinge r y x) := by
  let lam:=lossEnv m x y ka kb
  have lamc : lam≤c := (sup_ge_env m x y ka kb H.2.2.1 H.2.2.2.2.2.1 H.1 H.2.2.2.1 H.2.1 H.2.2.2.2.1 H.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2).trans (sup_upper m)
  have hc : c<1 := by unfold c; nlinarith [Real.sq_sqrt (show (0:ℝ)≤11 by norm_num),Real.sqrt_nonneg 11]
  let p:=(m:ℝ)+lam*(m:ℝ)/2
  have p0 : 0≤p := by dsimp [p,lam]; positivity
  have hp : p≤∑ j∈range m,weight j := by
    rw [sum_weight]
    have M : (0:ℝ)≤m := by positivity
    have L : lam≤1 := lamc.trans hc.le
    dsimp [p]
    nlinarith [mul_nonneg M (sub_nonneg.mpr L),sq_nonneg (m:ℝ)]
  obtain ⟨r,hr,h1,h2⟩:=exists_quantile m hm p p0 hp
  exact ⟨r,hr,quantile_ratio_improve m x y ka kb H r hr h1 h2⟩

#print axioms quantile_ratio_improve
#print axioms loss_common_quantile
end
end ManySure
