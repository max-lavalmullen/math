import MathProofs.OrderValueDirectionContinuity
namespace OrderValue
open Set Filter Topology Finset
noncomputable section

theorem compactB_eq_abstract {n:ℕ}(D:FDirection n)(K s e t:ℝ)(h:DirectionValid D K)(ep:0<e):
    compactB s D e t=abstractB s D e t:=by
  unfold compactB abstractB spreadMixB mixStage spreadStageB
  have E1:spreadStage (jLo s) (dProf D 1) e t=dShift D 1 (jLo s) e t:=
    finite_spread_correspondence _ _ (h.regW_mass 1) (h.regW_nonneg 1) _ _ _ ep
  have E2:spreadStage (jHi s) (dProf D 2) e t=dShift D 2 (jHi s) e t:=
    finite_spread_correspondence _ _ (h.regW_mass 2) (h.regW_nonneg 2) _ _ _ ep
  rw [E1,E2]
  have U:dLam D 1*t+dU D 1 (dZB D) t=dZB D+dOff D 1 t:=off_excess_correspondence _ _ _ _
  nlinarith only [congrArg (fun z:ℝ=>e*z) U]

theorem compactC_eq_abstract {n:ℕ}(D:FDirection n)(K e t:ℝ)(h:DirectionValid D K)(ep:0<e):
    compactC D e t=abstractC D e t:=by
  unfold compactC abstractC spreadMixC mixStage
  have E:spreadStage 1 (dProf D 3) e t=dShift D 3 1 e t:=
    finite_spread_correspondence _ _ (h.regW_mass 3) (h.regW_nonneg 3) _ _ _ ep
  rw [E]
  have U:dLam D 2*t+dU D 2 (dZC D) t=dZC D+dOff D 2 t:=off_excess_correspondence _ _ _ _
  nlinarith only [congrArg (fun z:ℝ=>e*z) U]

/-- At every bounded strike the rare representative of a positive ghost
mean differs only by a second-order algebraic term. -/
theorem compactA_abstract_error_identity {n:ℕ}(D:FDirection n)(K s e t:ℝ)(h:DirectionValid D K)
    (ep:0<e)(rare:e^2*t≤jLo s+e*(dDa D+dLam D 0*jLo s)):
    compactA s D e t-abstractA s D e t=
      e^2*(dLam D 0*(dDa D+dLam D 0*jLo s)+(1-e*dLam D 0)*dShift D 0 0 e t):=by
  unfold compactA abstractA lowShiftMixA mixStage lowShiftStage
  have E:spreadStage 0 (dProf D 0) e t=dShift D 0 0 e t:=
    finite_spread_correspondence _ _ (h.regW_mass 0) (h.regW_nonneg 0) _ _ _ ep
  have en:e^2≠0:=pow_ne_zero _ ep.ne'
  rw [if_neg en,E,max_eq_left ((le_div_iff₀ (sq_pos_of_pos ep)).mpr (by nlinarith only [rare]))]
  have U:dLam D 0*t+dU D 0 0 t=dOff D 0 t:=by
    simpa using off_excess_correspondence (dOffW D 0) (dOffX D 0) 0 t
  have H:e^2*((jLo s+e*(dDa D+dLam D 0*jLo s))/e^2)=jLo s+e*(dDa D+dLam D 0*jLo s):=by
    field_simp
  rw [H]
  nlinarith only [congrArg (fun z:ℝ=>e*z) U]

theorem compact_abstract_scaledClose {n:ℕ}(D:FDirection n)(K s:ℝ)(e:ℕ→ℝ)
    (h:DirectionValid D K)(Kp:0≤K)(ap:0<jLo s)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0)):
    ScaledClose e K (fun k t=>compactA s D (e k) t) (fun k t=>abstractA s D (e k) t) ∧
    ScaledClose e K (fun k t=>compactB s D (e k) t) (fun k t=>abstractB s D (e k) t) ∧
    ScaledClose e K (fun k t=>compactC D (e k) t) (fun k t=>abstractC D (e k) t):=by
  have ep' := ep.mono fun _ h=>h.le
  have e1:∀ᶠ k in atTop,0≤e k ∧ e k≤1:=ep'.and ((et.eventually_lt_const (show (0:ℝ)<1 by norm_num)).mono fun _ h=>h.le)
  refine ⟨?_,?_,?_⟩
  · intro δ δp
    let B:=|(0:ℝ)|+K+∑ j,dRegW D 0 j*|dRegX D 0 j|
    have Bp:0≤B:=add_nonneg (add_nonneg (abs_nonneg _) Kp)
      (sum_nonneg fun j _=>mul_nonneg (h.regW_nonneg 0 j) (abs_nonneg _))
    let da:=dDa D+dLam D 0*jLo s
    let L:=|dLam D 0*da|+B
    have Lp:0≤L:=add_nonneg (abs_nonneg _) Bp
    have Bd:StageBounded K B (fun k t=>dShift D 0 0 (e k) t):=
      fixed_shift_bounded e K 0 (dRegW D 0) (dRegX D 0) e1 (h.regW_nonneg 0) (h.regW_mass 0) Kp
    have W:Tendsto (fun k=>e k*dLam D 0) atTop (𝓝 0):=by simpa using et.mul_const (dLam D 0)
    have Q:Tendsto (fun k=>jLo s+e k*da) atTop (𝓝 (jLo s)):=by simpa using (et.mul_const da).const_add (jLo s)
    have R:Tendsto (fun k=>e k^2*K) atTop (𝓝 0):=by simpa using (et.pow 2).mul_const K
    have S:Tendsto (fun k=>e k*L) atTop (𝓝 0):=by simpa using et.mul_const L
    filter_upwards [ep,Bd,W.eventually_lt_const (show (0:ℝ)<1 by norm_num),R.eventually_lt Q ap,S.eventually_lt_const δp] with k ek hb hw rare hs t ht
    have Hrare:e k^2*t≤jLo s+e k*da:=(mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans rare.le
    rw [compactA_abstract_error_identity D K s (e k) t h ek Hrare,abs_mul,abs_pow,abs_of_pos ek]
    have w0:0≤e k*dLam D 0:=mul_nonneg ek.le (direction_lambda_nonneg h 0)
    have H:|dLam D 0*da+(1-e k*dLam D 0)*dShift D 0 0 (e k) t|≤L:=by
      calc
        _≤|dLam D 0*da|+|(1-e k*dLam D 0)*dShift D 0 0 (e k) t|:=abs_add_le _ _
        _≤L:=by
          rw [abs_mul (1-e k*dLam D 0) (dShift D 0 0 (e k) t),abs_of_nonneg (sub_nonneg.mpr hw.le)]
          have J:=mul_le_mul_of_nonneg_left (hb t ht) (sub_nonneg.mpr hw.le)
          dsimp [L]
          nlinarith only [J,mul_nonneg w0 Bp]
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (e k)),mul_le_mul_of_nonneg_left hs.le ek.le]
  · intro δ δp
    filter_upwards [ep] with k ek t ht
    rw [compactB_eq_abstract D K s (e k) t h ek,sub_self,abs_zero]
    positivity
  · intro δ δp
    filter_upwards [ep] with k ek t ht
    rw [compactC_eq_abstract D K (e k) t h ek,sub_self,abs_zero]
    positivity

#print axioms compactB_eq_abstract
#print axioms compactC_eq_abstract
#print axioms compactA_abstract_error_identity
#print axioms compact_abstract_scaledClose
end
end OrderValue
