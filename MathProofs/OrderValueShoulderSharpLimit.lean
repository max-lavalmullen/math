import MathProofs.OrderValueShoulderMean
namespace OrderValue
noncomputable section

def peakBase (a p : ℝ) := 3+a*(6+p)/4

lemma peak_base_envelope {a p D : ℝ} (a0 : 0≤a) (p0 : 0≤p) (p1 : p≤1)
    (hD1 : D≤a*(1+p)/2) (hD2 : D≤(1-p)*(1-a)) :
    optRetain*D≤2*(1-optRetain)*peakBase a p := by
  let A := balancedMean p
  let k := 2*(1-optRetain)
  have r0 := opt_retention_bounds.1
  have k0 : 0≤k := by dsimp [k]; linarith only [opt_retention_bounds.2]
  obtain ⟨HA,_H1,bal⟩ := balancedMean_extended p p0 p1
  have A0 : 0≤A := HA
  have B : A*(1+p)/2=(1-p)*(1-A) := by
    change (1-p)*A+p*(1+A/2)=1-A/2 at bal
    linarith only [bal]
  have E := ratio_limit_extended p p0 p1
  change optRetain*rLimit A p≤hLimit A p at E
  have bound : optRetain*(A*(1+p)/2)≤k*peakBase A p := by
    unfold rLimit hLimit at E
    unfold k peakBase
    linarith only [E]
  rcases le_total a A with leA | geA
  · by_cases pA : 0<A
    · have S := mul_le_mul_of_nonneg_left hD1 r0
      have H := mul_le_mul_of_nonneg_right bound a0
      have C : a*peakBase A p≤A*peakBase a p := by unfold peakBase; nlinarith only [leA]
      have C' := mul_le_mul_of_nonneg_left C k0
      apply le_of_mul_le_mul_right _ pA
      change (optRetain*D)*A ≤ (k*peakBase a p)*A
      have F := mul_le_mul_of_nonneg_right S A0
      nlinarith only [F,H,C']
    · have az : a=0 := by linarith only [pA,a0,leA]
      have d0 : D≤0 := by simpa only [az,zero_mul,zero_div] using hD1
      exact (mul_nonpos_of_nonneg_of_nonpos r0 d0).trans
        (mul_nonneg k0 (by simp [peakBase,az]))
  · have d := hD2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left geA 1) (sub_nonneg.mpr p1))
    rw [←B] at d
    have h : peakBase A p≤peakBase a p := by
      unfold peakBase
      have T := mul_le_mul_of_nonneg_right geA (by linarith only [p0] : 0≤6+p)
      linarith only [T]
    exact (mul_le_mul_of_nonneg_left d r0).trans (bound.trans (mul_le_mul_of_nonneg_left h k0))

lemma peak_light {a q b f : ℝ} (a0 : 0≤a) (a1 : a≤1) (q0 : 0≤q) (q1 : q≤1)
    (f0 : 0≤f) (f1 : f≤q*a/2) (bf : q+f≤b) (b1 : b≤1) :
    optRetain*peakD a q b f≤2*(1-optRetain)*peakH a q b f := by
  let w := peakW a q b f
  let s := peakLeft a q f
  have sw : s≤w := le_max_right _ _
  have bw : b≤w := le_max_left _ _
  have D : peakD a q b f=f+min (max 0 (a+b-1)) (max 0 (1-w)) := by
    unfold peakD
    rw [min_eq_left (by linarith only [f1] : f≤q*a-f),max_eq_right f0]
  have H : 3+3*a/2+f/2≤peakH a q b f := by
    unfold peakH
    linarith only [le_max_left (0:ℝ) (f-q*a/2),le_max_left (1:ℝ) ((a+b+w)/2)]
  have k0 : 0≤2*(1-optRetain) := by linarith only [opt_retention_bounds.2]
  have r0 := opt_retention_bounds.1
  have ft : f≤1-q := by linarith only [bf,b1]
  by_cases bs : s≤1
  · by_cases ap : 0<a
    · let p := 2*f/a
      have p0 : 0≤p := div_nonneg (by linarith only [f0]) ap.le
      have pq : p≤q := (div_le_iff₀ ap).mpr (by linarith only [f1])
      have pf : p*a=2*f := div_mul_cancel₀ _ ap.ne'
      have base : peakBase a p=3+3*a/2+f/2 := by
        unfold peakBase
        nlinarith only [pf]
      have tent : min (max 0 (a+b-1)) (max 0 (1-w))≤a/2 := by
        by_cases d : a+b-1≤a/2
        · exact (min_le_left _ _).trans (max_le (by linarith only [a0]) d)
        · exact (min_le_right _ _).trans (max_le (by linarith only [a0]) (by linarith only [d,bw]))
      have d1 : peakD a q b f≤a*(1+p)/2 := by rw [D]; nlinarith only [tent,pf]
      have d2 : peakD a q b f≤(1-p)*(1-a) := by
        rw [D]
        have tt := (min_le_right (max 0 (a+b-1)) (max 0 (1-w))).trans
          (max_le (sub_nonneg.mpr bs) (sub_le_sub_left sw 1))
        have cq := mul_le_mul_of_nonneg_right (sub_le_sub_left pq 1) (sub_nonneg.mpr a1)
        dsimp [s,peakLeft] at tt
        nlinarith only [tt,cq]
      apply (peak_base_envelope a0 p0 (pq.trans q1) d1 d2).trans
      exact mul_le_mul_of_nonneg_left (base.trans_le H) k0
    · have az : a=0 := le_antisymm (le_of_not_gt ap) a0
      have fz : f=0 := le_antisymm (by simpa [az] using f1) f0
      have dz : peakD a q b f=0 := by
        rw [D,az,fz,zero_add,zero_add,max_eq_left (sub_nonpos.mpr b1),min_eq_left (le_max_left _ _)]
      rw [dz,mul_zero]
      exact mul_nonneg k0 (by linarith only [H,a0,f0])
  · have wz : 1≤w := (le_of_not_ge bs).trans sw
    have dz : peakD a q b f=f := by
      rw [D,max_eq_left (sub_nonpos.mpr wz),min_eq_right (le_max_left _ _),add_zero]
    have fA : f*(2+a)≤a := by
      have F := mul_le_mul_of_nonneg_right ft a0
      nlinarith only [F,f1]
    have P : 27*a≤(2+a)*(6+3*a) := by
      have T := mul_nonneg (sub_nonneg.mpr a1) (show 0≤4-a by linarith only [a1])
      nlinarith only [T]
    have ff : 27*f≤6+3*a := by
      apply le_of_mul_le_mul_right _ (show 0<2+a by linarith only [a0])
      nlinarith only [P,mul_le_mul_of_nonneg_left fA (show (0:ℝ)≤27 by norm_num)]
    have opt : optRetain≤27/28 := by
      unfold optRetain
      have S : Real.sqrt (102:ℝ)≤52/5 := by nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
      linarith only [S]
    have hpos : 0≤peakH a q b f := by linarith only [H,a0,f0]
    have U := mul_le_mul_of_nonneg_right opt f0
    have V := mul_le_mul_of_nonneg_right (show (1:ℝ)/14≤2*(1-optRetain) by linarith only [opt]) hpos
    rw [dz]
    linarith only [U,V,H,ff,f0]

/-- Sharp constant throughout the limiting rare-spike model with a two-point shoulder. -/
theorem shoulder_general_lower {a l u q : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (l0 : 0≤l) (l1 : l≤1) (u1 : 1≤u) (q0 : 0≤q) (q1 : q≤1)
    (b1 : (1-q)*l+q*u≤1) :
    let F := fun t => t+a
    let G := shoulderGeneral l u q
    let Z := fun t : ℝ => max 1 t
    optRetain*rF F G Z≤hF F G Z := by
  dsimp only
  let f := q*(u-1)
  let b := (1-q)*l+q*u
  have f0 : 0≤f := mul_nonneg q0 (sub_nonneg.mpr u1)
  have bf : q+f≤b := by
    dsimp [f,b]
    nlinarith only [mul_nonneg (sub_nonneg.mpr q1) l0]
  have k0 : 0≤2*(1-optRetain) := by linarith only [opt_retention_bounds.2]
  have goal : optRetain*peakD a q b f≤2*(1-optRetain)*peakH a q b f := by
    rcases le_total f (q*a/2) with f1 | fm
    · exact peak_light a0 a1 q0 q1 f0 f1 bf b1
    · obtain ⟨H,D⟩ := shoulder_clip_above_midpoint (b:=b) a0 q0 fm
      have M := peak_light a0 a1 q0 q1
        (div_nonneg (mul_nonneg q0 a0) (by norm_num) : 0≤q*a/2)
        le_rfl ((add_le_add_left fm q).trans bf) b1
      exact (mul_le_mul_of_nonneg_left D opt_retention_bounds.1).trans
        (M.trans (mul_le_mul_of_nonneg_left H k0))
  obtain ⟨H,D⟩ := shoulder_general_exact a0 a1 l0 l1 u1 q0 q1 b1
  change optRetain*peakD a q b f≤2*(1-optRetain)*peakH a q b f at goal
  rw [←D,←H] at goal
  nlinarith only [goal]

#print axioms shoulder_general_lower

#print axioms peak_base_envelope
#print axioms peak_light
end
end OrderValue
