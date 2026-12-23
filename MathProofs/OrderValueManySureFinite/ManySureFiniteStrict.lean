import MathProofs.OrderValueManySureFinite.ManySureFiniteSharp
namespace ManySure
open OrderValue Finset Set
open scoped BigOperators
noncomputable section

theorem loss_sup_pos (m : ℕ) (hm : 0<m) : 0<lossSup m := by
  have H := qloss_le_sup m 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [diagQ_value m 0 hm _ (by norm_num) (by norm_num)] at H
  apply lt_of_lt_of_le _ H
  unfold Quad.val Quad.qn diagQ
  dsimp only
  apply div_pos
  · have T0 : T m 1=(m:ℝ)/2 := by norm_num [T,α,E] <;> ring
    rw [T0]
    have mpos : 0<(m:ℝ):=by exact_mod_cast hm
    nlinarith
  · exact Quad.dpos _ (diagQ_valid m 0 hm) _ (by norm_num)

theorem loss_env_le_sup (m : ℕ) (x y ka kb : ℝ) (H : feasible x y ka kb) :
    lossEnv m x y ka kb≤lossSup m := by
  rcases H with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  exact sup_ge_env m x y ka kb x1 y1 a0 b0 ax by' ha hb

theorem env_zero_x_le (m : ℕ) (y ka kb : ℝ) (H : feasible 0 y ka kb) :
    lossEnv m 0 y ka kb≤0 := by
  have a : ka=0 := le_antisymm H.2.1 H.1
  have b : kb=y := by
    have B:=H.2.2.2.2.2.2.2
    unfold raw at B
    linarith [H.2.2.2.2.1]
  rw [env_ratio m 0 y ka kb H]
  apply div_nonpos_of_nonpos_of_nonneg _ (denom_pos m 0 y ka kb H).le
  unfold num
  rw [a,b]
  have Hs : 0≤∑ j∈range m,weight j*(max 0 (hingeRaw j 0 y-0)+max 0 (hingeRaw j y 0-y)) := by
    apply sum_nonneg
    intro j hj
    exact mul_nonneg (weight_pos j).le (add_nonneg (le_max_left _ _) (le_max_left _ _))
  linarith

theorem raw_last_pos (j : ℕ) (x y : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y≤1) :
    0<hingeRaw j y x := by
  have A := mul_le_mul_of_nonneg_right (α_le_one (j+1)) (mul_nonneg (sub_nonneg.mpr hy) hx.le)
  rw [one_mul] at A
  unfold hingeRaw
  rw [←α_succ]
  nlinarith only [A,hxy,mul_pos hx (hx.trans_le hxy)]

theorem env_tail_branch (j : ℕ) (x y k : ℝ) (hk : hingeRaw j x y≤k) :
    env x k (cutoff j y)=cutoff j y+k := by
  unfold env
  apply max_eq_right
  have H : 1+x*cutoff j y-(cutoff j y+k)=hingeRaw j x y-k := by
    unfold cutoff hingeRaw;ring
  linarith

theorem raise_b_strict (m : ℕ) (hm : 0<m) (x y ka kb : ℝ) (H : feasible x y ka kb)
    (hxy : x≤y) (hx : 0<x) (hb : kb<hingeRaw (m-1) y x) :
    lossEnv m x y ka kb<lossSup m := by
  let k := hingeRaw (m-1) y x
  have kpos : 0<k := raw_last_pos _ x y hx hxy H.2.2.2.2.2.1.le
  have K : kb<k:=hb
  have B:=hinge_bounds (m-1) y x (H.2.2.2.1.trans H.2.2.2.2.1) H.2.2.2.2.2.1.le hx.le
  have HE : hinge (m-1) y x=k := max_eq_right kpos.le
  rw [HE] at B
  have F : feasible x y ka k :=
    ⟨H.1,H.2.1,H.2.2.1,B.1,B.2.1,H.2.2.2.2.2.1,H.2.2.2.2.2.2.1,B.2.2⟩
  have J (j : ℕ) (hj : j∈range m) : k≤hingeRaw j y x := by
    exact hingeRaw_antitone y x H.2.2.2.2.2.1.le hx.le (by have :=mem_range.mp hj;omega)
  have S : (∑ j∈range m,weight j*(max 0 (hingeRaw j y x-kb)))-
      (∑ j∈range m,weight j*(max 0 (hingeRaw j y x-k)))=(∑ j∈range m,weight j)*(k-kb) := by
    rw [←sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [max_eq_right (sub_nonneg.mpr ((le_of_lt K).trans (J j hj))),max_eq_right (sub_nonneg.mpr (J j hj))]
    ring
  let L:=lossEnv m x y ka kb
  have lc : L≤c := (loss_env_le_sup m x y ka kb H).trans (sup_upper m)
  have lc1 : L<1 := by
    have C : c<1 := by unfold c;nlinarith [Real.sq_sqrt (show (0:ℝ)≤11 by norm_num),Real.sqrt_nonneg 11]
    exact lt_of_le_of_lt lc C
  have hs : (∑ j∈range m,weight j) -(m:ℝ)-L*(m:ℝ)/2>0 := by
    rw [sum_weight]
    have M : 0<(m:ℝ) := by exact_mod_cast hm
    nlinarith [mul_pos M (sub_pos.mpr lc1),sq_nonneg (m:ℝ)]
  have Z : num m x y ka kb=L*denom m x y ka kb := by
    unfold L
    rw [env_ratio m x y ka kb H]
    field_simp [(denom_pos m x y ka kb H).ne']
  have N : num m x y ka k-num m x y ka kb =
      ((∑ j∈range m,weight j)-(m:ℝ))*(k-kb) := by
    unfold num
    simp only [mul_add,sum_add_distrib]
    linarith only [S] 
  have D : denom m x y ka k-denom m x y ka kb=(m:ℝ)/2*(k-kb) := by unfold denom;ring
  have G : 0<num m x y ka k-L*denom m x y ka k := by
    have F' := mul_pos hs (sub_pos.mpr K)
    have E : num m x y ka k-L*denom m x y ka k =
        ((∑ j∈range m,weight j)-(m:ℝ)-L*(m:ℝ)/2)*(k-kb) := by
      linear_combination N-L*D+Z
    rw [E];exact F'
  have G' : L<lossEnv m x y ka k := by
    rw [env_ratio m x y ka k F]
    exact (lt_div_iff₀ (denom_pos m x y ka k F)).2 (by linarith)
  exact G'.trans_le (loss_env_le_sup m x y ka k F)

theorem strict_actual_sorted {n p : ℕ} (m : ℕ) (hm : 0<m) (X : Law n) (Y : Law p)
    (mx : mu X=1) (my : mu Y=1) (hxy : stop X 1≤stop Y 1) :
    ((m:ℝ)+1)*(1-hidden m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1)/
      revealed m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1))<lossSup m := by
  let x:=stop X 1-1
  let y:=stop Y 1-1
  let ka:=stop X (1+y)-(1+y)
  let kb:=stop Y (1+x)-(1+x)
  have H : feasible x y ka kb:=law_feasible X Y mx my
  have x0:=H.1.trans H.2.1
  have y0:=H.2.2.2.1.trans H.2.2.2.2.1
  have xy : x≤y := by dsimp [x,y];linarith
  have L:=law_loss_le_env m X Y mx my
  change _≤lossEnv m x y ka kb at L
  by_cases hx : x=0
  · rw [hx] at H L
    exact L.trans_lt ((env_zero_x_le m y ka kb H).trans_lt (loss_sup_pos m hm))
  · have x0' : 0<x := lt_of_le_of_ne x0 (Ne.symm hx)
    by_cases K : kb<hingeRaw (m-1) y x
    · exact L.trans_lt (raise_b_strict m hm x y ka kb H xy x0' K)
    · have hK : hingeRaw (m-1) y x≤kb:=le_of_not_gt K
      have kbpos : 0<kb := (raw_last_pos (m-1) x y x0' xy H.2.2.2.2.2.1.le).trans_le hK
      have jmem : m-1∈range m := mem_range.mpr (by omega)
      have tc : cutoff (m-1) x<1+x := by
        unfold cutoff
        have G : (((m-1:ℕ):ℝ)+1)/weight (m-1)<1 := (div_lt_iff₀ (weight_pos _)).2 (by unfold weight;linarith)
        nlinarith [mul_pos (sub_pos.mpr G) x0']
      have Yend : 1+x<stop Y (1+x) := by dsimp [kb] at kbpos;linarith
      have hY := TwoSureSharp.stop_lip_right_strict Y (cutoff (m-1) x) (1+x) tc Yend
      have SY : env y kb (cutoff (m-1) x)<stop Y (cutoff (m-1) x) := by
        rw [env_tail_branch _ _ _ _ hK]
        dsimp [kb];linarith
      have RR : revealed m (env x ka) (env y kb) x y=revealed m (stop X) (stop Y) x y := by
        unfold revealed rn
        rw [env_last x y ka H.2.2.2.2.2.2.1,env_last y x kb H.2.2.2.2.2.2.2]
        have A : 1+y+ka=stop X (1+y) := by dsimp [ka];ring
        have B : 1+x+kb=stop Y (1+x) := by dsimp [kb];ring
        rw [A,B]
      have rp : 0<revealed m (env x ka) (env y kb) x y := by
        unfold revealed rn
        rw [env_last x y ka H.2.2.2.2.2.2.1,env_last y x kb H.2.2.2.2.2.2.2]
        have ka0:=H.1
        positivity
      have HH : hidden m (env x ka) (env y kb) x y<hidden m (stop X) (stop Y) x y := by
        unfold hidden hn
        apply div_lt_div_of_pos_right _ (by positivity)
        apply add_lt_add_left
        apply sum_lt_sum
        · intro j hj
          exact mul_le_mul_of_nonneg_left (add_le_add
            (stop_env_lower X mx y (cutoff j y) (cutoff_ge j y y0) (cutoff_le j y y0))
            (stop_env_lower Y my x (cutoff j x) (cutoff_ge j x x0) (cutoff_le j x x0))) (weight_pos j).le
        · exact ⟨m-1,jmem,mul_lt_mul_of_pos_left
            (add_lt_add_of_le_of_lt (stop_env_lower X mx y _ (cutoff_ge _ y y0) (cutoff_le _ y y0)) SY)
            (weight_pos _)⟩
      have strict : ((m:ℝ)+1)*(1-hidden m (stop X) (stop Y) x y/revealed m (stop X) (stop Y) x y)<lossEnv m x y ka kb := by
        unfold lossEnv
        rw [RR] at rp ⊢
        exact mul_lt_mul_of_pos_left (sub_lt_sub_left (div_lt_div_of_pos_right HH rp) _) (by positivity)
      exact strict.trans_le (loss_env_le_sup m x y ka kb H)

theorem finite_actual_strict (m : ℕ) (hm : 0<m) (n p : ℕ) (X : Law n) (Y : Law p)
    (mx : mu X=1) (my : mu Y=1) : actualLoss m (stop X) (stop Y)<exactScaled m := by
  rw [←exactScaled_eq m hm,finite_actual_formula m X Y mx my]
  rcases le_total (stop X 1) (stop Y 1) with H|H
  · exact strict_actual_sorted m hm X Y mx my H
  · have A (a b : ℝ→ℝ) (x y : ℝ) : hidden m a b x y=hidden m b a y x := by
      unfold hidden hn
      have S : (∑ j∈range m,weight j*(a (cutoff j y)+b (cutoff j x)))=
           ∑ j∈range m,weight j*(b (cutoff j x)+a (cutoff j y)) := by
        apply sum_congr rfl;intro j hj;rw [add_comm]
      rw [S];ring_nf
    have B (a b : ℝ→ℝ) (x y : ℝ) : revealed m a b x y=revealed m b a y x := by unfold revealed rn;ring_nf
    rw [A,B]
    exact strict_actual_sorted m hm Y X my mx H

theorem exact_integrable_nonattainment (m : ℕ) (hm : 0<m) :
    (1-exactScaled m/((m:ℝ)+1))∉retentionSet m := by
  rintro ⟨t,ht,eq⟩
  rw [exact_loss_sets] at ht
  obtain ⟨n,p,X,Y,mx,my,rfl⟩:=ht
  have H:=finite_actual_strict m hm n p X Y mx my
  rw [finite_actual_formula m X Y mx my] at H
  have pp : 0<(m:ℝ)+1 := by positivity
  have J := (div_lt_div_of_pos_right H pp)
  linarith

#print axioms finite_actual_strict
#print axioms exact_integrable_nonattainment
end
end ManySure
