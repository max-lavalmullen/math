import MathProofs.OrderValueManySureSecondOrder.ManySureSecondOrderStability
namespace ManySure
open Filter Topology
noncomputable section

theorem maximizing_index_limits (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (H : ∀ᶠ m in atTop, r m<m ∧ l m≤r m+1 ∧ 0≤y m ∧ y m≤1 ∧
     (bpQ m (r m) (l m)).val (y m)=exactScaled m) :
    Tendsto (fun m=>Lindex m (l m)) atTop (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun m=>Lindex m (r m+1)) atTop (𝓝 (Real.sqrt (2+c))) := by
  have Y:=maximizer_y_limit r l y H
  obtain ⟨B,A⟩:=maximizer_alpha_limit r l y H
  obtain ⟨G1,G2⟩:=maximizing_gaps_zero r l y H
  have YA:=cont_A0.tendsto.comp Y
  rw [A0_ys] at YA
  have YB := (B.mul Y).div_const 2
  simp only [one_mul] at YB
  have Y0:=ys_bounds.1
  have Y1:0<1-ys:=by linarith [ys_bounds.2]
  have C:0<2+c:=by linarith [c_properties.1]
  have J1 := agap_stability _ _ _ ys (ys/2) Y0 (by positivity) YA YB
    (H.mono (fun m z=>Lindex_pos m (l m) (by omega))) G1
  have EQ1:Real.sqrt ys/Real.sqrt (ys/2)=Real.sqrt 2:=by
    have D:0<Real.sqrt (ys/2):=Real.sqrt_pos.2 (by positivity)
    apply (div_eq_iff D.ne').2
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    congr 1;ring
  rw [EQ1] at J1
  have YC:=cont_C0.tendsto.comp Y
  rw [C0_ys] at YC
  have XA:=B.mul YC
  simp only [one_mul] at XA
  have DY : Tendsto (fun m=>1-y m) atTop (𝓝 (1-ys)) := tendsto_const_nhds.sub Y
  have XB := (((B.mul A).mul Y).mul DY).div_const 2
  simp only [one_mul] at XB
  have U:0<ys*(1-ys)*(1+c/2):=by
    have H:0<1+c/2:=by linarith [c_properties.1]
    positivity
  have V:0<ys*(1-ys)/2:=by positivity
  have J2:=agap_stability _ _ _ _ _ U V XA XB
    (H.mono (fun m z=>Lindex_pos m (r m+1) (by omega))) G2
  have EQ2:Real.sqrt (ys*(1-ys)*(1+c/2))/Real.sqrt (ys*(1-ys)/2)=Real.sqrt (2+c):=by
    have D:=Real.sqrt_pos.2 V
    apply (div_eq_iff D.ne').2
    rw [←Real.sqrt_mul C.le]
    congr 1;ring
  rw [EQ2] at J2
  exact ⟨J1,J2⟩

#print axioms maximizing_index_limits
end
end ManySure
