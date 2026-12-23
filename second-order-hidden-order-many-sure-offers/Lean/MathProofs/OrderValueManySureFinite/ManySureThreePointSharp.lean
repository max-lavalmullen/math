import MathProofs.OrderValueManySureFinite.ManySureFiniteStrict
namespace ManySure
open OrderValue Set Filter Topology
noncomputable section

def threeLosses (m : ℕ) : Set ℝ := {r | ∃ X Y : Law 3,
  mu X=1 ∧ mu Y=1 ∧ r=actualLoss m (stop X) (stop Y)}

theorem three_subset (m : ℕ) : threeLosses m⊆losses m := by
  rintro r ⟨X,Y,mx,my,rfl⟩
  exact ⟨3,3,X,Y,mx,my,finite_actual_formula m X Y mx my⟩

theorem three_bdd (m : ℕ) : BddAbove (threeLosses m) :=
  (losses_bdd m).mono (three_subset m)

theorem three_nonempty (m : ℕ) : (threeLosses m).Nonempty := by
  let X := envLaw 0 0 (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨actualLoss m (stop X) (stop X),X,X,?_,?_,rfl⟩ <;> exact envLaw_mean 0 0 _ _ _ 0

theorem three_sup_ge_env (m : ℕ) (x y ka kb : ℝ) (H : feasible x y ka kb) :
    lossEnv m x y ka kb≤sSup (threeLosses m) := by
  rcases H with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  let X (n : ℕ):=envLaw x ka x1 a0 ax n
  let Y (n : ℕ):=envLaw y kb y1 b0 by' n
  have mx (n : ℕ):mu (X n)=1:=envLaw_mean x ka x1 a0 ax n
  have my (n : ℕ):mu (Y n)=1:=envLaw_mean y kb y1 b0 by' n
  have T:=envLaw_ratio_limit m x y ka kb x1 y1 a0 b0 ax by' ha hb
  have HH := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(m:ℝ)+1) atTop (𝓝 ((m:ℝ)+1))).mul (tendsto_const_nhds.sub T :
    Tendsto (fun n=>1-hidden m (stop (X n)) (stop (Y n)) (stop (X n) 1-1) (stop (Y n) 1-1) /
      revealed m (stop (X n)) (stop (Y n)) (stop (X n) 1-1) (stop (Y n) 1-1)) atTop
      (𝓝 (1-hidden m (env x ka) (env y kb) x y/revealed m (env x ka) (env y kb) x y)))
  apply le_of_tendsto (show Tendsto _ atTop (𝓝 (lossEnv m x y ka kb)) from HH)
  filter_upwards with n
  rw [←finite_actual_formula m (X n) (Y n) (mx n) (my n)]
  exact le_csSup (three_bdd m) ⟨X n,Y n,mx n,my n,rfl⟩

theorem three_loss_sup_eq (m : ℕ) : sSup (threeLosses m)=lossSup m := by
  apply le_antisymm
  · apply csSup_le (three_nonempty m)
    intro r hr
    exact le_csSup (losses_bdd m) (three_subset m hr)
  · rw [exact_env_sup m]
    apply csSup_le (envLosses_nonempty m)
    rintro r ⟨x,y,ka,kb,H,rfl⟩
    exact three_sup_ge_env m x y ka kb H

def threeRetentions (m : ℕ) : Set ℝ := (fun z : ℝ=>1-z/((m:ℝ)+1)) '' threeLosses m

theorem exact_three_point_retention (m : ℕ) (hm : 0<m) :
    IsGLB (threeRetentions m) (1-exactScaled m/((m:ℝ)+1)) := by
  have P : 0<(m:ℝ)+1 := by positivity
  have E : sSup (threeLosses m)=exactScaled m := (three_loss_sup_eq m).trans (exactScaled_eq m hm)
  constructor
  · rintro a ⟨t,ht,rfl⟩
    have H:=le_csSup (three_bdd m) ht
    rw [E] at H
    exact sub_le_sub_left (div_le_div_of_nonneg_right H P.le) _
  · intro l hl
    have U : ((m:ℝ)+1)*(1-l) ∈ upperBounds (threeLosses m) := by
      intro t ht
      have K:=hl (show (1-t/((m:ℝ)+1))∈threeRetentions m from ⟨t,ht,rfl⟩)
      have W : t/((m:ℝ)+1)≤1-l := by linarith
      exact (div_le_iff₀ P).1 W |>.trans_eq (mul_comm _ _)
    have S:=csSup_le (three_nonempty m) U
    rw [E] at S
    have H : exactScaled m/((m:ℝ)+1)≤1-l := (div_le_iff₀ P).2 (S.trans_eq (mul_comm _ _))
    linarith

#print axioms three_loss_sup_eq
#print axioms exact_three_point_retention
end
end ManySure
