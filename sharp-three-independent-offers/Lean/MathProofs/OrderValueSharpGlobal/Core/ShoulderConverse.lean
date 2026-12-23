import MathProofs.OrderValueSharpGlobal.Joins.ShoulderLimitJoint
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

def shoulderF (t : ℝ) : ℝ := optimalA+t
def shoulderG (t : ℝ) : ℝ := (1-shoulderQStar)*max optimalA t+
    shoulderQStar*max (1+optimalA/2) t
def shoulderJ (t : ℝ) : ℝ := max 1 t

structure StageConverges (F : ℕ→ℝ→ℝ) (G : ℝ→ℝ) : Prop where
  lip : ∀ i, ∀ s t, |F i s-F i t|≤|s-t|
  point : ∀ t≥0, Tendsto (fun i => F i t) atTop (𝓝 (G t))
  nonneg : ∀ t≥0, 0≤G t

theorem stage_converges_apply {F : ℕ→ℝ→ℝ} {G : ℝ→ℝ}
    (h : StageConverges F G) {u : ℕ→ℝ} {t : ℝ} (t0 : 0≤t)
    (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun i => F i (u i)) atTop (𝓝 (G t)) := by
  apply shoulder_real_tendsto_of_eventual_error (h.point t t0)
    (v := fun i => F i t) (e := fun i => |u i-t|)
  · simpa only [sub_self,abs_zero] using (hu.sub_const t).abs
  · exact Eventually.of_forall (fun i => h.lip i (u i) t)

theorem stage_converges_pair {F G : ℕ→ℝ→ℝ} {f g : ℝ→ℝ}
    (hF : StageConverges F f) (hG : StageConverges G g) :
    Tendsto (fun i => pairF (F i) (G i)) atTop (𝓝 (pairF f g)) :=
  stage_converges_apply hF (hG.nonneg 0 le_rfl) (hG.point 0 le_rfl)

theorem stage_converges_avg {F G : ℕ→ℝ→ℝ} {f g : ℝ→ℝ}
    (hF : StageConverges F f) (hG : StageConverges G g) :
    Tendsto (fun i => avgF (F i) (G i)) atTop (𝓝 (avgF f g)) :=
  ((stage_converges_pair hF hG).add (stage_converges_pair hG hF)).div_const 2

theorem stage_converges_payoffs {F G J : ℕ→ℝ→ℝ} {f g j : ℝ→ℝ}
    (A : StageConverges F f) (B : StageConverges G g) (C : StageConverges J j) :
    Tendsto (fun i => hF (F i) (G i) (J i)) atTop (𝓝 (hF f g j)) ∧
    Tendsto (fun i => rF (F i) (G i) (J i)) atTop (𝓝 (rF f g j)) := by
  have P {F G : ℕ→ℝ→ℝ} {f g : ℝ→ℝ} (A : StageConverges F f) (B : StageConverges G g) :
      0≤pairF f g := A.nonneg _ (B.nonneg 0 le_rfl)
  have V {F G : ℕ→ℝ→ℝ} {f g : ℝ→ℝ} (A : StageConverges F f) (B : StageConverges G g) :
      0≤avgF f g := by unfold avgF; linarith only [P A B,P B A]
  have H := stage_converges_apply A (V B C) (stage_converges_avg B C)
  have H₂ := stage_converges_apply B (V C A) (stage_converges_avg C A)
  have H₃ := stage_converges_apply C (V A B) (stage_converges_avg A B)
  have R₁ := stage_converges_apply A (P B C) (stage_converges_pair B C)
  have R₂ := stage_converges_apply A (P C B) (stage_converges_pair C B)
  have R₃ := stage_converges_apply B (P C A) (stage_converges_pair C A)
  have R₄ := stage_converges_apply B (P A C) (stage_converges_pair A C)
  have R₅ := stage_converges_apply C (P A B) (stage_converges_pair A B)
  have R₆ := stage_converges_apply C (P B A) (stage_converges_pair B A)
  exact ⟨((H.add H₂).add H₃).div_const 3,
    (((((R₁.add R₂).add R₃).add R₄).add R₅).add R₆).div_const 6⟩

theorem shoulder_optA_exact : optimalA = (24-2*Real.sqrt 102)/7 := by
  have K := candidate_k_interval
  change 1769950275/10000000000≤exactK ∧ exactK≤1769950277/10000000000 at K
  have d : 16-9*exactK≠0 := by linarith only [K.2]
  have R : (Real.sqrt (102:ℝ))^2=102 := Real.sq_sqrt (by norm_num)
  unfold optimalA
  apply (div_eq_iff d).2
  unfold exactK
  nlinarith only [R]

theorem shoulder_qstar_bounds : 0≤shoulderQStar ∧ shoulderQStar≤1 := by
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
  have d : 0<1+optimalA/2-optimalA := by linarith only [A.2]
  rw [←shoulder_qstar_eq]
  exact ⟨div_nonneg (by linarith only [A.2]) d.le,
    (div_le_one d).2 (by linarith only [A.1])⟩

theorem shoulder_limit_payoff_value :
    0<rF shoulderF shoulderG shoulderJ ∧
    hF shoulderF shoulderG shoulderJ/rF shoulderF shoulderG shoulderJ=
      (267+4*Real.sqrt 102)/321 := by
  let a:=optimalA
  let b:=1-a/2
  let c:=1+a/2
  let q:=shoulderQStar
  let g:=1+q*a/2
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤a ∧ a≤542998590/1000000000 at A
  have Q : 0≤q ∧ q≤1 := shoulder_qstar_bounds
  have a0 : 0≤a := by linarith only [A.1]
  have a1 : a≤1 := by linarith only [A.2]
  have b1 : b≤1 := by dsimp [b]; linarith
  have a_c : a≤c := by dsimp [c]; linarith
  have c1 : 1≤c := by dsimp [c]; linarith
  have qa : q*(c-a)=b-a := by
    have d : c-a≠0 := by dsimp [c]; linarith
    have E : (b-a)/(c-a)=q := shoulder_qstar_eq
    linarith only [(div_eq_iff d).1 E]
  have Q0 : shoulderG 0=b := by
    change (1-q)*max a 0+q*max c 0=b
    rw [max_eq_left a0,max_eq_left (by linarith : 0≤c)]
    linarith only [qa]
  have Qa : shoulderG a=b := by
    change (1-q)*max a a+q*max c a=b
    rw [max_self,max_eq_left a_c]
    linarith only [qa]
  have Q1 : shoulderG 1=g := by
    change (1-q)*max a 1+q*max c 1=g
    rw [max_eq_right a1,max_eq_left c1]; dsimp [g,c]; ring
  have Qc : shoulderG c=c := by
    change (1-q)*max a c+q*max c c=c
    rw [max_eq_right a_c,max_self]; ring
  have Qplus : shoulderG (a+1)=a+1 := by
    change (1-q)*max a (a+1)+q*max c (a+1)=a+1
    rw [max_eq_right (by linarith),max_eq_right (by dsimp [c]; linarith)]
    ring
  have pFG : pairF shoulderF shoulderG=c := by
    unfold pairF; rw [Q0]; change a+b=c; dsimp [b,c]; ring
  have pFJ : pairF shoulderF shoulderJ=a+1 := by unfold pairF shoulderF shoulderJ; simp; rfl
  have pGF : pairF shoulderG shoulderF=b := by
    unfold pairF; have E : shoulderF 0=a := by simp [shoulderF,a]
    rw [E,Qa]
  have pGJ : pairF shoulderG shoulderJ=g := by
    unfold pairF; have E : shoulderJ 0=1 := by norm_num [shoulderJ]
    rw [E,Q1]
  have pJF : pairF shoulderJ shoulderF=1 := by unfold pairF; simpa [shoulderF,shoulderJ,a] using max_eq_left a1
  have pJG : pairF shoulderJ shoulderG=1 := by unfold pairF; rw [Q0]; exact max_eq_left b1
  have avg1 : avgF shoulderJ shoulderF=c := by unfold avgF; rw [pJF,pFJ]; dsimp [c]; ring
  have avg2 : avgF shoulderF shoulderG=1 := by unfold avgF; rw [pFG,pGF]; dsimp [b,c]; ring
  have HE : hF shoulderF shoulderG shoulderJ=(a+(g+1)/2+c+1)/3 := by
    unfold hF
    rw [avg1,avg2,Qc]
    unfold avgF
    rw [pGJ,pJG]
    simp [shoulderF,shoulderJ,a]
  have RE : rF shoulderF shoulderG shoulderJ=(3*a+2*g+c+3)/6 := by
    unfold rF
    rw [pGJ,pJG,pJF,pFJ,pFG,pGF,Q1,Qplus]
    change (a+g+(a+1)+g+(a+1)+max 1 c+max 1 b)/6=_
    rw [max_eq_right c1,max_eq_left b1]; ring
  have g1 : 1≤g := by dsimp [g]; nlinarith only [mul_nonneg Q.1 a0]
  have Rpos : 0<rF shoulderF shoulderG shoulderJ := by rw [RE]; linarith
  refine ⟨Rpos,?_⟩
  apply (div_eq_iff Rpos.ne').2
  rw [HE,RE]
  have R : (Real.sqrt (102:ℝ))^2=102 := Real.sq_sqrt (by norm_num)
  dsimp [a,c,g,q]
  rw [shoulder_optA_exact]
  unfold shoulderQStar
  ring_nf
  nlinarith only [R, congrArg (fun x : ℝ => x*Real.sqrt 102) R]

theorem integral_stage_lipschitz_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ)
    (ix : Integrable X P) (s t : ℝ) :
    |integralStage P X s-integralStage P X t|≤|s-t| := by
  have H : stageLE (integralStage P X) (integralStage P X) 0 :=
    integral_stageLE P ix ix (by simp)
  have H₁ := H s t |s-t| (abs_nonneg _) (by linarith only [le_abs_self (s-t)])
  have H₂ := H t s |s-t| (abs_nonneg _) (by linarith only [neg_le_abs (s-t)])
  exact abs_le.2 ⟨by linarith only [H₂],by linarith only [H₁]⟩

theorem integral_shoulder_stoploss_converse
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : ℕ→Ω→ℝ) (Y : ℕ→Ξ→ℝ) (Z : ℕ→Γ→ℝ)
    (ix : ∀ i, Integrable (X i) P) (iy : ∀ i, Integrable (Y i) Q) (iz : ∀ i, Integrable (Z i) S)
    (lx : ∀ t≥0, Tendsto (fun i => integralStage P (X i) t) atTop (𝓝 (shoulderF t)))
    (ly : ∀ t≥0, Tendsto (fun i => integralStage Q (Y i) t) atTop (𝓝 (shoulderG t)))
    (lz : ∀ t≥0, Tendsto (fun i => integralStage S (Z i) t) atTop (𝓝 (shoulderJ t))) :
    Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321)) := by
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
  have q := shoulder_qstar_bounds
  have nx : ∀ t≥0, 0≤shoulderF t := by intro t ht; unfold shoulderF; linarith only [A.1,ht]
  have ny : ∀ t≥0, 0≤shoulderG t := by
    intro t ht; unfold shoulderG
    exact add_nonneg (mul_nonneg (sub_nonneg.2 q.2) (ht.trans (le_max_right _ _)))
      (mul_nonneg q.1 (ht.trans (le_max_right _ _)))
  have nz : ∀ t≥0, 0≤shoulderJ t := by intro t ht; exact ht.trans (le_max_right _ _)
  have L := stage_converges_payoffs
    ⟨fun i => integral_stage_lipschitz_test P (X i) (ix i),lx,nx⟩
    ⟨fun i => integral_stage_lipschitz_test Q (Y i) (iy i),ly,ny⟩
    ⟨fun i => integral_stage_lipschitz_test S (Z i) (iz i),lz,nz⟩
  rw [←shoulder_limit_payoff_value.2]
  exact L.1.div L.2 shoulder_limit_payoff_value.1.ne'

#print axioms stage_converges_payoffs
#print axioms shoulder_optA_exact
#print axioms shoulder_qstar_bounds
#print axioms shoulder_limit_payoff_value
#print axioms integral_stage_lipschitz_test
#print axioms integral_shoulder_stoploss_converse
end
end SharpIntervals
