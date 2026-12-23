import MathProofs.OrderValueShoulderIntegrable
namespace OrderValue
open MeasureTheory
noncomputable section

theorem rare_scaled_transfer {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (iy : Integrable Y P)
    (b1 : integralStage P Y 0 ≤ 1)
    {a e : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (e0 : 0 < e) (e1 : e ≤ 1) (high : 2*e ≤ a)
    {c : ℝ} (c0 : 0≤c) (c1 : c≤1)
    (base : c*rF (fun t=>t+a) (integralStage P Y) (fun t=>max 1 t) ≤
      hF (fun t=>t+a) (integralStage P Y) (fun t=>max 1 t)) :
    c * rF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t => max 1 t)
    ≤ hF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t => max 1 t) + ((5-3*c)/6)*e := by
  let X := rare a e a0 e0 e1
  let G := integralStage P Y
  let Z := fun t : ℝ => max 1 t
  let F := fun t : ℝ => t + a
  change c * rF (stop X) G Z ≤ hF (stop X) G Z + ((5-3*c)/6)*e
  have gg : stageLE G G 0 :=
    integral_stageLE P iy iy (by simp)
  have zz : stageLE Z Z 0 := by
    intro s t d hd hs
    unfold Z
    have u := le_max_left (1:ℝ) t
    have v := le_max_right (1:ℝ) t
    exact max_le (by linarith) (by linarith)
  have gx (t : ℝ) : G t ≤ G 0 + max 0 t := by
    simpa using gg t 0 (max 0 t) (le_max_left _ _) (by simpa using le_max_right (0:ℝ) t)
  have gb : 0 ≤ G 0 := by
    unfold G integralStage
    exact integral_nonneg fun ω => le_max_right (Y ω) 0
  have sx (t : ℝ) : stop X t = (1-e)*max 0 t + e*max (a/e) t := by
    exact (two_calc e 0 (a/e) t e0.le e1 le_rfl (div_nonneg a0 e0.le)).2
  have ex : e*(a/e)=a := mul_div_cancel₀ _ e0.ne'
  have se (t : ℝ) (ht : 0≤t) :
      F t - e*t ≤ stop X t ∧ stop X t ≤ F t := by
    rw [sx, max_eq_right ht]
    have l := mul_le_mul_of_nonneg_left (le_max_left (a/e) t) e0.le
    have u : max (a/e) t ≤ a/e+t :=
      max_le (by linarith) (by linarith [div_nonneg a0 e0.le])
    have m := mul_le_mul_of_nonneg_left u e0.le
    constructor <;> dsimp [F] <;> nlinarith only [l,m,ex]
  have s0 : stop X 0 = a := by
    have hh := se 0 le_rfl
    dsimp [F] at hh
    exact le_antisymm (by linarith only [hh.2]) (by linarith only [hh.1])
  have gn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G t :=
    integral_nonneg fun ω => ht.trans (le_max_right (Y ω) t)
  have zn (t : ℝ) : 0 ≤ Z t := zero_le_one.trans (le_max_left 1 t)
  have z0 : Z 0 = 1 := by norm_num [Z]
  have f0 : F 0 = a := by simp [F]
  have sg := se (G 0) gb
  have sz := se (Z 0) (zn 0)
  have lin (t : ℝ) (t0 : 0 ≤ t) (t2 : t ≤ 2) : stop X t = F t - e*t := by
    have h : t ≤ a/e := (le_div_iff₀ e0).2 (by
      have z := mul_le_mul_of_nonneg_right t2 e0.le
      linarith only [z,high])
    rw [sx, max_eq_right t0, max_eq_left h, ex]
    dsimp [F]
    ring
  have sgL : F (G 0) ≤ stop X (G 0)+e := by
    have m := mul_le_mul_of_nonneg_left b1 e0.le
    change e * G 0 ≤ e * 1 at m
    linarith only [sg.1,m]
  have szL : F (Z 0) ≤ stop X (Z 0)+e := by linarith only [sz.1,show e*Z 0=e by rw [z0,mul_one]]
  have p1 : 0 ≤ pairF G Z := gn _ (zn 0)
  have p2 : 0 ≤ pairF Z G := zn _
  have p1u : pairF G Z ≤ 2 := by
    unfold pairF
    have hh := gx 1
    rw [z0]
    norm_num at hh
    linarith
  have p2eq : pairF Z G = 1 := by
    unfold pairF Z
    exact max_eq_left b1
  have p2u : pairF Z G ≤ 2 := by rw [p2eq]; norm_num
  let w := avgF G Z
  have w0 : 0 ≤ w := by dsimp [w,avgF]; linarith only [p1,p2]
  have wu : w ≤ 3/2 := by dsimp [w,avgF]; linarith only [p1u,p2eq]
  have vL := lin w w0 (by linarith only [wu])
  have j1 : avgF Z F ≤ avgF Z (stop X) + e/2 := by
    unfold avgF pairF
    rw [s0,f0]
    linarith only [szL]
  have j2 : avgF F G ≤ avgF (stop X) G + e/2 := by
    unfold avgF pairF
    rw [s0,f0]
    linarith only [sgL]
  have j1' := gg _ _ _ (by positivity) j1
  have j2' := zz _ _ _ (by positivity) j2
  have H : hF F G Z ≤ hF (stop X) G Z + (w+1)*e/3 := by
    unfold hF
    change (F w + G (avgF Z F) + Z (avgF F G))/3 ≤
      (stop X w + G (avgF Z (stop X)) + Z (avgF (stop X) G))/3 + (w+1)*e/3
    nlinarith only [vL,j1',j2']
  have r3 : G (pairF Z (stop X)) = G (pairF Z F) := by simp [pairF,s0,f0]
  have r6 : Z (pairF G (stop X)) = Z (pairF G F) := by simp [pairF,s0,f0]
  have r4 := gg (pairF (stop X) Z) (pairF F Z) 0 le_rfl (by simpa [pairF] using sz.2)
  have r5 := zz (pairF (stop X) G) (pairF F G) 0 le_rfl (by simpa [pairF] using sg.2)
  have R : rF (stop X) G Z ≤ rF F G Z - w*e/3 := by
    have ew : 2*w = pairF G Z + pairF Z G := by dsimp [w,avgF]; ring
    have ew' := congrArg (fun t : ℝ => e*t) ew
    unfold rF
    nlinarith only [lin _ p1 p1u,lin _ p2 p2u,r3,r4,r5,r6,ew']
  have K := base
  change c * rF F G Z ≤ hF F G Z at K
  have M := mul_le_mul_of_nonneg_left R c0
  have U := mul_le_mul_of_nonneg_right (sub_nonneg.mpr c1)
    (mul_nonneg (sub_nonneg.mpr wu) e0.le)
  have rem : 0 ≤ (1-c)*((3/2-w)*e) := by simpa using U
  have E : c*(rF F G Z-w*e/3) =
      c*rF F G Z-c*w*e/3 := by ring
  have J : (1-c)*((3/2-w)*e)/3 =
      ((5-3*c)/6)*e-((w+1)*e/3-c*w*e/3) := by ring
  rw [E] at M
  have rem' : 0 ≤ (1-c)*((3/2-w)*e)/3 := div_nonneg rem (by norm_num)
  rw [J] at rem'
  linarith only [M,K,H,rem']


theorem rare_revealed_one_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (iy : Integrable Y P) (a e : ℝ) (a0 : 0≤a) (e0 : 0<e) (e1 : e≤1) :
    1≤rF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t=>max 1 t) := by
  let X := rare a e a0 e0 e1
  let F := stop X
  let G := integralStage P Y
  let Z := fun t : ℝ=>max 1 t
  change 1≤rF F G Z
  have f (t : ℝ) : t≤F t := stop_ge_level X t
  have g (t : ℝ) : t≤G t := by
    unfold G integralStage
    have h := integral_mono (integrable_const t) (integrable_stage_max P iy t)
      (fun ω => le_max_right (Y ω) t)
    simp at h
    exact h
  have z (t : ℝ) : 1≤Z t := le_max_left _ _
  have A := (z 0).trans ((g _).trans (f (G (Z 0))))
  have B := (z (G 0)).trans (f (Z (G 0)))
  have C := (z (F 0)).trans (g (Z (F 0)))
  have D := (z 0).trans ((f _).trans (g (F (Z 0))))
  have E := z (F (G 0))
  have W := z (G (F 0))
  unfold rF pairF
  linarith only [A,B,C,D,E,W]

#print axioms rare_revealed_one_le

#print axioms rare_scaled_transfer
end
end OrderValue
