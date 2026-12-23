import MathProofs.OrderValueShoulderIntegrable
namespace OrderValue
open MeasureTheory
noncomputable section

lemma half_max_drop {x y z h : ℝ} (hh : 0 ≤ h)
    (hy : y ≤ x-h ∨ y ≤ z) :
    2*(max z ((x+y)/2)-max z ((x-h+y)/2)) ≤ max z x-max z (x-h) := by
  rcases hy with hy | hy <;> simp only [max_def] <;> split_ifs <;> linarith

lemma half_stage_drop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (iy : Integrable Y P) {x y h : ℝ}
    (hh : 0 ≤ h) (hy : y ≤ x-h) :
    2*(integralStage P Y ((x+y)/2)-integralStage P Y ((x-h+y)/2)) ≤
      integralStage P Y x-integralStage P Y (x-h) := by
  have I (t : ℝ) := integrable_stage_max P iy t
  unfold integralStage
  rw [← integral_sub (I ((x+y)/2)) (I ((x-h+y)/2)),
      ← integral_const_mul, ← integral_sub (I x) (I (x-h))]
  exact integral_mono (((I _).sub (I _)).const_mul _) ((I _).sub (I _))
    (fun ω => half_max_drop hh (Or.inl hy))

theorem rare_small_spike_low_continuation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hy : Measurable Y)
    (iy : Integrable Y P) (pos : ∀ ω, 0 ≤ Y ω)
    (b1 : integralStage P Y 0 ≤ 1)
    {a e : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (e0 : 0 < e) (e1 : e ≤ 1) (high : 2*e ≤ a)
    (low : integralStage P Y a ≤ 1) :
    optRetain * rF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t => max 1 t)
    ≤ hF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t => max 1 t) + (1-optRetain)*(5*e/6) := by
  let X := rare a e a0 e0 e1
  let G := integralStage P Y
  let Z := fun t : ℝ => max 1 t
  let F := fun t : ℝ => t + a
  change optRetain * rF (stop X) G Z ≤ hF (stop X) G Z + (1-optRetain)*(5*e/6)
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
  have sb : stop X (G 0)=a+G 0-e*G 0 := by
    rw [lin _ gb (by linarith only [b1])]
    dsimp [F]
    ring
  have s1 : stop X 1=1+a-e := by rw [lin 1 (by norm_num) (by norm_num)]; simp [F]
  have za : Z a=1 := max_eq_left a1
  have A1 : avgF Z F=(1+a+1)/2 := by simp [avgF,pairF,f0,z0,za,F] <;> ring
  have A1e : avgF Z (stop X)=(1+a-e+1)/2 := by
    unfold avgF pairF
    rw [s0,z0,za,s1]
    ring
  have A2 : avgF F G=(a+G 0+G a)/2 := by simp [avgF,pairF,f0,F,add_comm]
  have A2e : avgF (stop X) G=(a+G 0-e*G 0+G a)/2 := by simp [avgF,pairF,s0,sb]
  have D1 := half_stage_drop P iy e0.le (x:=1+a) (y:=1) (by linarith only [high,e0])
  change 2*(G ((1+a+1)/2)-G ((1+a-e+1)/2)) ≤ G (1+a)-G (1+a-e) at D1
  have D2 := half_max_drop (mul_nonneg e0.le gb) (x:=a+G 0) (z:=1)
    (Or.inr (show G a≤1 from low))
  change 2*(Z ((a+G 0+G a)/2)-Z ((a+G 0-e*G 0+G a)/2)) ≤
    Z (a+G 0)-Z (a+G 0-e*G 0) at D2
  let H := hF F G Z
  let He := hF (stop X) G Z
  let R := rF F G Z
  let Re := rF (stop X) G Z
  have eqH : 3*(H-He)=e*w+(G ((1+a+1)/2)-G ((1+a-e+1)/2))+
        (Z ((a+G 0+G a)/2)-Z ((a+G 0-e*G 0+G a)/2)) := by
    unfold H He hF
    rw [A1,A1e,A2,A2e]
    change _ * ((F w + _ + _)/3-(stop X w+_+_)/3) = _
    rw [vL]
    ring
  have eqR : 6*(R-Re)=2*e*w+(G (1+a)-G (1+a-e))+
      (Z (a+G 0)-Z (a+G 0-e*G 0)) := by
    have ew : 2*w = pairF G Z + pairF Z G := by dsimp [w,avgF]; ring
    have ew' := congrArg (fun t : ℝ=>e*t) ew
    unfold R Re rF
    rw [lin _ p1 p1u,lin _ p2 p2u]
    simp only [pairF,z0,s0,f0,s1,sb,za]
    rw [show F (G 0) = a+G 0 by dsimp [F]; ring]
    simp only [pairF,z0,za] at ew'
    nlinarith only [ew']
  have grow := gg (1+a) (1+a-e) e e0.le (by linarith)
  have zrow := zz (a+G 0) (a+G 0-e*G 0) (e*G 0) (mul_nonneg e0.le gb) (by linarith)
  have eb := mul_le_mul_of_nonneg_left b1 e0.le
  have ew := mul_le_mul_of_nonneg_left wu e0.le
  have p : H-He ≤ R-Re := by linarith only [D1,D2,eqH,eqR]
  have q : R-Re ≤ 5*e/6 := by
    change e*G 0≤e*1 at eb
    nlinarith only [eqR,grow,zrow,eb,ew]
  have K : optRetain*R ≤ H := rare_limit_arbitrary_integrable_shoulder P Y hy iy pos b1 a0 a1
  change optRetain*Re≤He+(1-optRetain)*(5*e/6)
  have M := mul_le_mul_of_nonneg_left q (sub_nonneg.mpr opt_retention_bounds.2)
  have J : (1-optRetain)*(R-Re)=(R-Re)-optRetain*R+optRetain*Re := by ring
  rw [J] at M
  linarith only [p,K,M]

#print axioms rare_small_spike_low_continuation
end
end OrderValue
