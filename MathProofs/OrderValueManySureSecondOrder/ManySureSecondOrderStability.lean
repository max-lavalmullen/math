import MathProofs.OrderValueManySureSecondOrder.ManySureSecondOrderTrial
namespace ManySure
open Filter Topology
noncomputable section

def agap (a b t : ℝ) := a/t+b*t-2*Real.sqrt (a*b)

theorem agap_sq (a b t : ℝ) (ha : 0≤a) (hb : 0≤b) (ht : 0<t) :
    agap a b t*t=(Real.sqrt a-Real.sqrt b*t)^2 := by
  unfold agap
  rw [Real.sqrt_mul ha,sub_sq,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  field_simp [ht.ne']
  <;> ring

theorem agap_stability (a b t : ℕ→ℝ) (A B : ℝ) (ha : 0<A) (hb : 0<B)
    (HA : Tendsto a atTop (𝓝 A)) (HB : Tendsto b atTop (𝓝 B))
    (HT : ∀ᶠ n in atTop, 0<t n)
    (HG : Tendsto (fun n=>agap (a n) (b n) (t n)) atTop (𝓝 0)) :
    Tendsto t atTop (𝓝 (Real.sqrt A/Real.sqrt B)) := by
  have P : 0<Real.sqrt B:=Real.sqrt_pos.2 hb
  have S: Tendsto (fun n=>2*Real.sqrt (a n*b n)) atTop (𝓝 (2*Real.sqrt (A*B))) :=
    tendsto_const_nhds.mul (HA.mul HB).sqrt
  let C:=2*Real.sqrt (A*B)+1
  have T:=HG.add S
  have G: ∀ᶠ n in atTop, agap (a n) (b n) (t n)+2*Real.sqrt (a n*b n)<C := by
    apply (tendsto_order.1 T).2
    unfold C;linarith
  have U : ∀ᶠ n in atTop, 0≤a n ∧ B/2<b n ∧ 0<t n ∧ t n≤2*C/B := by
    filter_upwards [G, (tendsto_order.1 HA).1 0 ha, (tendsto_order.1 HB).1 (B/2) (by linarith),HT] with n h an bn tn
    have V : b n*t n<C := by
      unfold agap at h
      linarith [div_nonneg an.le tn.le]
    refine ⟨an.le,bn,tn,?_⟩
    apply (le_div_iff₀ hb).2
    have K:=mul_lt_mul_of_pos_right bn tn
    nlinarith only [K,V]
  have C0 : 0≤2*C/B := by unfold C;positivity
  have J : Tendsto (fun n=>(Real.sqrt (a n)-Real.sqrt (b n)*t n)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n=>agap (a n) (b n) (t n)*(2*C/B)) atTop (𝓝 0) from by simpa using HG.mul tendsto_const_nhds)
      (Eventually.of_forall (fun n=>sq_nonneg _))
    filter_upwards [U] with n h
    have b0:0≤b n:=by linarith [h.2.1]
    have K:=amgm_gap (a n) (b n) (t n) h.1 b0 h.2.2.1
    rw [←agap_sq _ _ _ h.1 b0 h.2.2.1]
    exact mul_le_mul_of_nonneg_left h.2.2.2 (by unfold agap;linarith)
  have D:Tendsto (fun n=>|Real.sqrt (a n)-Real.sqrt (b n)*t n|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using J.sqrt
  have Z:Tendsto (fun n=>Real.sqrt (a n)-Real.sqrt (b n)*t n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    simpa [Real.dist_eq] using (tendsto_order.1 D).2 ε he
  have W:=HA.sqrt.sub Z
  have W' : Tendsto (fun n=>Real.sqrt (b n)*t n) atTop (𝓝 (Real.sqrt A)) := by
    simpa using W
  have V:=W'.div HB.sqrt P.ne'
  apply V.congr'
  filter_upwards [(tendsto_order.1 HB.sqrt).1 0 P] with n h
  exact mul_div_cancel_left₀ (t n) h.ne'

theorem maximizing_scaled_gap_limit (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (H : ∀ᶠ m in atTop, r m<m ∧ l m≤r m+1 ∧ 0≤y m ∧ y m≤1 ∧
     (bpQ m (r m) (l m)).val (y m)=exactScaled m) :
    Tendsto (fun m=>scale m*(limiting 1 (y m)-(bpQ m (r m) (l m)).val (y m))) atTop (𝓝 secondG) := by
  have Y:=maximizer_y_limit r l y H
  obtain ⟨B,A⟩:=maximizer_alpha_limit r l y H
  have N:=normD_limit r l y Y B A
  have R:=remG_limit r l y Y B A
  have L:=lowerCorrection_limit r l y Y B A
  have P:=D0_pos ys ys_bounds.1.le
  have T:=(L.add R).div N P.ne'
  rw [add_zero,mul_div_cancel_right₀ _ P.ne'] at T
  have ap:=cont_A0.tendsto.comp Y
  rw [A0_ys] at ap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' T second_order_limit
  · filter_upwards [H,(tendsto_order.1 ap).1 0 ys_bounds.1] with m h ha
    exact correction_lower m (r m) (l m) h.1 h.2.1 _ h.2.2.1 h.2.2.2.1 ha.le
  · filter_upwards [H] with m h
    rw [h.2.2.2.2]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (limit_one_le_c _ h.2.2.1) _) (Real.sqrt_nonneg _)

theorem maximizing_y_rate (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (H : ∀ᶠ m in atTop, r m<m ∧ l m≤r m+1 ∧ 0≤y m ∧ y m≤1 ∧
     (bpQ m (r m) (l m)).val (y m)=exactScaled m) :
    Tendsto (fun m=>scale m*(y m-ys)^2) atTop (𝓝 0) := by
  have G:=second_order_limit.sub (maximizing_scaled_gap_limit r l y H)
  rw [sub_self] at G
  have K : Tendsto (fun m=>scale m*(c-limiting 1 (y m))) atTop (𝓝 0) := by
    apply G.congr'
    filter_upwards [H] with m h
    rw [h.2.2.2.2]
    ring
  have Y:=maximizer_y_limit r l y H
  have D : Tendsto (fun m=>D0 (y m)) atTop (𝓝 (D0 ys)) := by
    have C : Continuous D0:=by unfold D0;fun_prop
    exact C.continuousAt.tendsto.comp Y
  have P : (3*c+2)/2≠0:=by linarith [c_properties.1]
  have J:=(K.mul D).div_const ((3*c+2)/2)
  simp only [zero_mul,zero_div] at J
  apply J.congr'
  filter_upwards [H] with m h
  rw [limit_one_exact_gap _ h.2.2.1]
  change scale m*((3*c+2)/2*(y m-ys)^2/D0 (y m))*D0 (y m)/((3*c+2)/2)=_
  rw [←mul_div_assoc,div_mul_cancel₀ _ (D0_pos _ h.2.2.1).ne']
  rw [show scale m*((3*c+2)/2*(y m-ys)^2)=(scale m*(y m-ys)^2)*((3*c+2)/2) by ring,mul_div_cancel_right₀ _ P]

theorem maximizing_gaps_zero (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (H : ∀ᶠ m in atTop, r m<m ∧ l m≤r m+1 ∧ 0≤y m ∧ y m≤1 ∧
     (bpQ m (r m) (l m)).val (y m)=exactScaled m) :
    Tendsto (fun m=>agap (A0 (y m)) (α (l m)*y m/2) (Lindex m (l m))) atTop (𝓝 0) ∧
    Tendsto (fun m=>agap (α (l m)*C0 (y m)) (α (l m)*α (r m+1)*y m*(1-y m)/2)
       (Lindex m (r m+1))) atTop (𝓝 0) := by
  have Y:=maximizer_y_limit r l y H
  obtain ⟨B,A⟩:=maximizer_alpha_limit r l y H
  have N:=normD_limit r l y Y B A
  have R:=remG_limit r l y Y B A
  have L:=lowerCorrection_limit r l y Y B A
  have G:=maximizing_scaled_gap_limit r l y H
  have T:=(G.mul N).sub (L.add R)
  rw [add_zero,sub_self] at T
  let g (m : ℕ) := agap (A0 (y m)) (α (l m)*y m/2) (Lindex m (l m))
  let h (m : ℕ) := agap (α (l m)*C0 (y m)) (α (l m)*α (r m+1)*y m*(1-y m)/2) (Lindex m (r m+1))
  have Z : Tendsto (fun m=>g m+h m) atTop (𝓝 0) := by
    apply T.congr'
    filter_upwards [H] with m j
    rw [scaled_value_gap m _ _ j.1 j.2.1 _ j.2.2.1]
    have P := (div_pos ((bpQ m (r m) (l m)).dpos (bpQ_valid m (r m) (l m) j.1 j.2.1) (y m) j.2.2.1)
      (show 0<(m:ℝ) by exact_mod_cast (show 0<m by omega))).ne'
    change normD m (r m) (l m) (y m)≠0 at P
    rw [div_mul_cancel₀ _ P]
    unfold g h agap lowerCorrection
    ring
  have ap:=cont_A0.tendsto.comp Y
  rw [A0_ys] at ap
  have NN : ∀ᶠ m in atTop, 0≤g m ∧ 0≤h m := by
    filter_upwards [H,(tendsto_order.1 ap).1 0 ys_bounds.1] with m j ha
    have hm:0<m:=by omega
    have b:=α_nonneg (l m)
    have a:=α_nonneg (r m+1)
    have y0:=j.2.2.1
    have y1:0≤1-y m:=by linarith [j.2.2.2.1]
    have t0:0≤2-y m:=by linarith [j.2.2.2.1]
    have v:0≤limiting 1 (y m):=by unfold limiting;positivity
    have ca:0≤C0 (y m):=by unfold C0;positivity
    have F:=amgm_gap (A0 (y m)) (α (l m)*y m/2) _ ha.le (by positivity) (Lindex_pos m (l m) hm)
    have K:=amgm_gap (α (l m)*C0 (y m)) (α (l m)*α (r m+1)*y m*(1-y m)/2)
      _ (by positivity) (by positivity) (Lindex_pos m (r m+1) hm)
    unfold g h agap
    exact ⟨by linarith only [F],by linarith only [K]⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Z (NN.mono (fun _ z=>z.1)) (NN.mono (fun _ z=>by linarith [z.2])),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Z (NN.mono (fun _ z=>z.2)) (NN.mono (fun _ z=>by linarith [z.1]))⟩

#print axioms agap_stability
#print axioms maximizing_y_rate
#print axioms maximizing_gaps_zero
end
end ManySure
