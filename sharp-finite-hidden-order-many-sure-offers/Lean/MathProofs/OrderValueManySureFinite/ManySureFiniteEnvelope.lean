import MathProofs.OrderValueManySure.ManySureAsymptotic
import MathProofs.OrderValueTwoSure.TwoSureStrictStage
namespace ManySure
open scoped BigOperators
open OrderValue Finset Set
noncomputable section

def feasible (x y kA kB : ℝ) : Prop :=
  0≤kA ∧ kA≤x ∧ x<1 ∧ 0≤kB ∧ kB≤y ∧ y<1 ∧ raw x y≤kA ∧ raw y x≤kB

theorem finite_x_lt_one {n : ℕ} (X : Law n) (mx : mu X=1) :
    stop X 1-1<1 := by
  by_contra! h
  have h1 : 1<stop X 1 := by linarith
  have H := TwoSureSharp.stop_lip_right_strict X 0 1 (by norm_num) h1
  rw [TwoSureSharp.stop_at_zero X,mx] at H
  linarith

theorem stop_env_lower {n : ℕ} (X : Law n) (mx : mu X=1) (y t : ℝ)
    (ht : 1≤t) (ht' : t≤1+y) :
    env (stop X 1-1) (stop X (1+y)-(1+y)) t≤stop X t := by
  unfold env
  apply max_le
  · exact TwoSureSharp.stop_lower_line X mx t ht
  · linarith [TwoSureSharp.stop_lip_right X t (1+y) ht']

theorem law_feasible {n p : ℕ} (X : Law n) (Y : Law p) (mx : mu X=1) (my : mu Y=1) :
  let x:=stop X 1-1
  let y:=stop Y 1-1
  feasible x y (stop X (1+y)-(1+y)) (stop Y (1+x)-(1+x)) := by
  dsimp only
  let x:=stop X 1-1
  let y:=stop Y 1-1
  let kA:=stop X (1+y)-(1+y)
  let kB:=stop Y (1+x)-(1+x)
  have x0 : 0≤x := by dsimp [x]; linarith [stop_ge_mu X 1,mx]
  have y0 : 0≤y := by dsimp [y]; linarith [stop_ge_mu Y 1,my]
  have ha : raw x y≤kA := by
    have H:=TwoSureSharp.stop_lower_line X mx (1+y) (by linarith)
    change 1+x*(1+y)≤stop X (1+y) at H
    unfold raw kA; nlinarith
  have hb : raw y x≤kB := by
    have H:=TwoSureSharp.stop_lower_line Y my (1+x) (by linarith)
    change 1+y*(1+x)≤stop Y (1+x) at H
    unfold raw kB; nlinarith
  change feasible x y kA kB
  refine ⟨?_,?_,finite_x_lt_one X mx,?_,?_,finite_x_lt_one Y my,ha,hb⟩
  · dsimp [kA]; linarith [stop_ge_level X (1+y)]
  · dsimp [kA,x]; linarith [TwoSureSharp.stop_lip_right X 1 (1+y) (by linarith)]
  · dsimp [kB]; linarith [stop_ge_level Y (1+x)]
  · dsimp [kB,y]; linarith [TwoSureSharp.stop_lip_right Y 1 (1+x) (by linarith)]

theorem cutoff_ge (j : ℕ) (y : ℝ) (hy : 0≤y) : 1≤cutoff j y := by
  unfold cutoff weight
  have H : 0≤((j:ℝ)+1)/((j:ℝ)+2)*y := by positivity
  linarith

theorem law_loss_le_env {n p : ℕ} (m : ℕ) (X : Law n) (Y : Law p) (mx : mu X=1) (my : mu Y=1) :
  let x:=stop X 1-1
  let y:=stop Y 1-1
  ((m:ℝ)+1)*(1-hidden m (stop X) (stop Y) x y/revealed m (stop X) (stop Y) x y)
      ≤lossEnv m x y (stop X (1+y)-(1+y)) (stop Y (1+x)-(1+x)) := by
  dsimp only
  let x:=stop X 1-1
  let y:=stop Y 1-1
  let kA:=stop X (1+y)-(1+y)
  let kB:=stop Y (1+x)-(1+x)
  have H : feasible x y kA kB:=law_feasible X Y mx my
  rcases H with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  have x0:=a0.trans ax
  have y0:=b0.trans by'
  have RR : revealed m (env x kA) (env y kB) x y=revealed m (stop X) (stop Y) x y := by
    unfold revealed rn
    rw [env_last x y kA ha,env_last y x kB hb]
    have A : 1+y+kA=stop X (1+y) := by dsimp [kA]; ring
    have B : 1+x+kB=stop Y (1+x) := by dsimp [kB]; ring
    rw [A,B]
  have rp : 0<revealed m (env x kA) (env y kB) x y := by
    unfold revealed rn
    rw [env_last x y kA ha,env_last y x kB hb]
    positivity
  have HH : hidden m (env x kA) (env y kB) x y≤hidden m (stop X) (stop Y) x y := by
    unfold hidden hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add_left
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (add_le_add
      (stop_env_lower X mx y (cutoff j y) (cutoff_ge j y y0) (cutoff_le j y y0))
      (stop_env_lower Y my x (cutoff j x) (cutoff_ge j x x0) (cutoff_le j x x0))) (by unfold weight; positivity)
  change _≤lossEnv m x y kA kB
  unfold lossEnv
  rw [RR] at rp ⊢
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right HH rp.le) _) (by positivity)

def envLosses (m : ℕ) : Set ℝ := {v | ∃ x y kA kB, feasible x y kA kB ∧ v=lossEnv m x y kA kB}

theorem envLosses_nonempty (m : ℕ) : (envLosses m).Nonempty := by
  refine ⟨lossEnv m 0 0 0 0,0,0,0,0,?_,rfl⟩
  norm_num [feasible,raw]

theorem envLosses_bdd (m : ℕ) : BddAbove (envLosses m) := by
  refine ⟨lossSup m,?_⟩
  rintro v ⟨x,y,kA,kB,⟨a0,ax,x1,b0,by',y1,ha,hb⟩,rfl⟩
  exact sup_ge_env m x y kA kB x1 y1 a0 b0 ax by' ha hb

theorem exact_env_sup (m : ℕ) : lossSup m=sSup (envLosses m) := by
  apply le_antisymm
  · apply csSup_le (losses_nonempty m)
    rintro v ⟨n,p,X,Y,mx,my,rfl⟩
    exact (law_loss_le_env m X Y mx my).trans
      (le_csSup (envLosses_bdd m) ⟨_,_,_,_,law_feasible X Y mx my,rfl⟩)
  · apply csSup_le (envLosses_nonempty m)
    rintro v ⟨x,y,kA,kB,⟨a0,ax,x1,b0,by',y1,ha,hb⟩,rfl⟩
    exact sup_ge_env m x y kA kB x1 y1 a0 b0 ax by' ha hb

#print axioms exact_env_sup
#print axioms law_loss_le_env
end
end ManySure
