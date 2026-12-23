import MathProofs.OrderValueShoulderIntegrable
namespace OrderValue
open MeasureTheory
noncomputable section

theorem rare_signed_spike_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (iy : Integrable Y P)
    (b1 : integralStage P Y 0 ≤ 1)
    {a e : ℝ} (a0 : 0 ≤ a) (e0 : 0 < e) (e1 : e ≤ 1) :
    let F := fun t : ℝ => t+a
    let S := stop (rare a e a0 e0 e1)
    let G := integralStage P Y
    let Z := fun t : ℝ => max 1 t
    hF F G Z-optRetain*rF F G Z-e ≤ hF S G Z-optRetain*rF S G Z := by
  dsimp only
  let X := rare a e a0 e0 e1
  let G := integralStage P Y
  let Z := fun t : ℝ => max 1 t
  let F := fun t : ℝ => t + a
  change hF F G Z-optRetain*rF F G Z-e ≤ hF (stop X) G Z-optRetain*rF (stop X) G Z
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
  have p2u : pairF Z G ≤ 2 := by
    unfold pairF Z
    exact max_le (by norm_num) (b1.trans (by norm_num))
  have v := se (avgF G Z) (by unfold avgF; linarith only [p1,p2])
  have tv : avgF G Z ≤ 2 := by unfold avgF; linarith only [p1u,p2u]
  have vL : F (avgF G Z) ≤ stop X (avgF G Z)+2*e := by
    have t := mul_le_mul_of_nonneg_left tv e0.le
    linarith only [v.1,t]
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
  have H : hF F G Z ≤ hF (stop X) G Z + e := by
    unfold hF
    linarith only [vL,j1',j2']
  have r3 : G (pairF Z (stop X)) = G (pairF Z F) := by simp [pairF,s0,f0]
  have r6 : Z (pairF G (stop X)) = Z (pairF G F) := by simp [pairF,s0,f0]
  have r4 := gg (pairF (stop X) Z) (pairF F Z) 0 le_rfl (by simpa [pairF] using sz.2)
  have r5 := zz (pairF (stop X) G) (pairF F G) 0 le_rfl (by simpa [pairF] using sg.2)
  have R : rF (stop X) G Z ≤ rF F G Z := by
    unfold rF
    linarith only [(se _ p1).2,(se _ p2).2,r3,r4,r5,r6]
  linarith only [H,mul_le_mul_of_nonneg_left R opt_retention_bounds.1]

#print axioms rare_signed_spike_error
end
end OrderValue
