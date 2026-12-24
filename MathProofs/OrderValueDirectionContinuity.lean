import MathProofs.OrderValueFiniteDirection
namespace OrderValue
open Set Filter Topology Finset
noncomputable section

theorem StageBounded.mono_bound {K L L':ℝ}{F:ℕ→ℝ→ℝ}
    (h:StageBounded K L F)(hle:L≤L'):StageBounded K L' F:=
  h.mono fun _ hn t ht=>(hn t ht).trans hle

theorem StageBounded.mix {K L:ℝ}{F G:ℕ→ℝ→ℝ}{a:ℕ→ℝ}
    (h:StageBounded K L F)(h':StageBounded K L G)
    (w:∀ᶠ k in atTop,0≤a k ∧ a k≤1):StageBounded K L (fun k t=>(1-a k)*F k t+a k*G k t):=by
  filter_upwards [h,h',w] with k hf hg hw t ht
  calc
    |(1-a k)*F k t+a k*G k t|≤|(1-a k)*F k t|+|a k*G k t|:=abs_add_le _ _
    _≤L:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw.2),abs_of_nonneg hw.1]
      nlinarith only [mul_le_mul_of_nonneg_left (hf t ht) (sub_nonneg.mpr hw.2),mul_le_mul_of_nonneg_left (hg t ht) hw.1]

theorem limit_direction_valid {n:ℕ}(D:ℕ→FDirection n)(d:FDirection n)(K:ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d j))):DirectionValid d K:=by
  constructor
  · intro i j
    exact ge_of_tendsto (hv _) (h.mono fun _ h=>h.regW_nonneg i j)
  · intro i
    have H:Tendsto (fun k=>∑ j,dRegW (D k) i j) atTop (𝓝 (∑ j,dRegW d i j)):=tendsto_finset_sum _ (fun j _=>hv _)
    have E:∀ᶠ k in atTop,(∑ j,dRegW (D k) i j)=1:=h.mono fun _ h=>h.regW_mass i
    exact tendsto_nhds_unique H (tendsto_const_nhds.congr' (E.mono fun _ h=>h.symm))
  · intro j
    exact ge_of_tendsto (hv _) (h.mono fun _ h=>h.lowX_nonneg j)
  · intro i j
    exact ge_of_tendsto (hv _) (h.mono fun _ h=>h.offW_nonneg i j)
  · intro i j
    exact ge_of_tendsto (hv _) (h.mono fun _ h=>h.offX_nonneg i j)
  · intro i j
    exact le_of_tendsto (hv _) (h.mono fun _ h=>h.offX_bound i j)
  · exact ge_of_tendsto (hv _) (h.mono fun _ h=>h.zB_nonneg)
  · exact ge_of_tendsto (hv _) (h.mono fun _ h=>h.zC_nonneg)

/-- Under coordinate convergence, all three compactified direction stages
agree with the limiting direction up to uniformly o(e) on [0,K]. -/
theorem compact_directions_scaledClose {n:ℕ}(D:ℕ→FDirection n)(d:FDirection n)(e:ℕ→ℝ)(s K:ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(hd:DirectionValid d K)(Kp:0≤K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d j)))
    (e0:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (q0:0<jQ s)(q1:jQ s<1):
    ScaledClose e K (fun k t=>compactA s (D k) (e k) t) (fun k t=>compactA s d (e k) t) ∧
    ScaledClose e K (fun k t=>compactB s (D k) (e k) t) (fun k t=>compactB s d (e k) t) ∧
    ScaledClose e K (fun k t=>compactC (D k) (e k) t) (fun k t=>compactC d (e k) t):=by
  have ep:=e0.mono fun _ h=>h.le
  have e1:∀ᶠ k in atTop,0≤e k ∧ e k≤1:=ep.and ((et.eventually_lt_const (show (0:ℝ)<1 by norm_num)).mono fun _ h=>h.le)
  have lam (i:Fin 3):Tendsto (fun k=>dLam (D k) i) atTop (𝓝 (dLam d i)):=tendsto_finset_sum _ (fun j _=>hv _)
  have w (i:Fin 3):∀ᶠ k in atTop,0≤e k*dLam (D k) i ∧ e k*dLam (D k) i≤1:=by
    have E:Tendsto (fun k=>e k*dLam (D k) i) atTop (𝓝 0):=by simpa using et.mul (lam i)
    filter_upwards [ep,h,E.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with k ek hk hl
    exact ⟨mul_nonneg ek (direction_lambda_nonneg hk i),hl.le⟩
  have dq:Tendsto (fun k=>dDq (D k)) atTop (𝓝 (dDq d)):=hv _
  have Q:Tendsto (fun k=>jQ s+e k*dDq (D k)) atTop (𝓝 (jQ s)):=by simpa using (et.mul dq).const_add (jQ s)
  have qw:∀ᶠ k in atTop,0≤jQ s+e k*dDq (D k) ∧ jQ s+e k*dDq (D k)≤1:=
    ((Q.eventually_const_lt q0).and (Q.eventually_lt_const q1)).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have Q':Tendsto (fun k=>jQ s+e k*dDq d) atTop (𝓝 (jQ s)):=by simpa using (et.mul_const (dDq d)).const_add (jQ s)
  have qw':∀ᶠ k in atTop,0≤jQ s+e k*dDq d ∧ jQ s+e k*dDq d≤1:=
    ((Q'.eventually_const_lt q0).and (Q'.eventually_lt_const q1)).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have sc (i:Fin 4)(c:ℝ):ScaledClose e K (fun k t=>dShift (D k) i c (e k) t) (fun k t=>dShift d i c (e k) t):=
    finite_shift_scaledClose e K c (fun k=>dRegW (D k) i) (fun k=>dRegX (D k) i) (dRegW d i) (dRegX d i) ep
      (h.mono fun _ h=>h.regW_nonneg i) (h.mono fun _ h=>h.regW_mass i) (hd.regW_mass i) (fun j=>hv _) (fun j=>hv _)
  have oc (i:Fin 3):UniformClose K (fun k=>dOff (D k) i) (fun _=>dOff d i):=
    finite_off_uniformClose K (fun k=>dOffW (D k) i) (fun k=>dOffX (D k) i) (dOffW d i) (dOffX d i)
      (h.mono fun _ h=>h.offW_nonneg i) (fun j=>by rw [abs_of_nonneg (hd.offX_nonneg i j)];exact hd.offX_bound i j)
      (fun j=>hv _) (fun j=>hv _)
  let L (i:Fin 4)(c:ℝ):=|c|+K+∑ j,dRegW d i j*|dRegX d i j|
  have Lp (i:Fin 4)(c:ℝ):0≤L i c:=add_nonneg (add_nonneg (abs_nonneg _) Kp)
    (sum_nonneg fun j _=>mul_nonneg (hd.regW_nonneg i j) (abs_nonneg _))
  have sb (i:Fin 4)(c:ℝ):StageBounded K (L i c) (fun k t=>dShift d i c (e k) t):=
    fixed_shift_bounded e K c (dRegW d i) (dRegX d i) e1 (hd.regW_nonneg i) (hd.regW_mass i) Kp
  have LA:=scaled_varying_contamination ep (lam 0) (w 0) (sc 0 0) (oc 0) (sb 0 0) (Lp 0 0)
  have da:Tendsto (fun k=>dDa (D k)) atTop (𝓝 (dDa d)):=hv _
  have a:=ScaledClose.add (ScaledClose.add (ScaledClose.refl e K (fun _ _=>jLo s) ep) (scaled_constant e (fun k=>dDa (D k)) K (dDa d) ep da)) LA
  refine ⟨?_,?_,?_⟩
  · simpa only [compactA,add_assoc] using a
  · let LB:=L 1 (jLo s)+L 2 (jHi s)
    have LBp:0≤LB:=add_nonneg (Lp 1 _) (Lp 2 _)
    have b1:StageBounded K LB (fun k t=>dShift d 1 (jLo s) (e k) t):=(sb 1 _).mono_bound (by dsimp [LB];linarith only [Lp 2 (jHi s)])
    have b2:StageBounded K LB (fun k t=>dShift d 2 (jHi s) (e k) t):=(sb 2 _).mono_bound (by dsimp [LB];linarith only [Lp 1 (jLo s)])
    have mb:=scaled_varying_mix ep dq qw (sc 1 (jLo s)) (sc 2 (jHi s)) b1 b2 LBp
    have FB:=StageBounded.mix b1 b2 qw'
    have CB:=scaled_varying_contamination ep (lam 1) (w 1) mb (oc 1) FB LBp
    have Z:=scaled_constant e (fun k=>dZB (D k)) K (dZB d) ep (hv _)
    exact ScaledClose.add CB Z
  · have CC:=scaled_varying_contamination ep (lam 2) (w 2) (sc 3 1) (oc 2) (sb 3 1) (Lp 3 1)
    have Z:=scaled_constant e (fun k=>dZC (D k)) K (dZC d) ep (hv _)
    exact ScaledClose.add CC Z

#print axioms limit_direction_valid
#print axioms compact_directions_scaledClose
end
end OrderValue
