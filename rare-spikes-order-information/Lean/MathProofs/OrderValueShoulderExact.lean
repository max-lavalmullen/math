import MathProofs.OrderValueShoulderClip
namespace OrderValue
noncomputable section

lemma peak_jensen {c x y : ℝ} (hy : y≤x) :
    max c x + max c y - 2*max c ((x+y)/2) =
      min (max 0 (x-c)) (max 0 (c-y)) := by
  by_cases hcx : x≤c
  · rw [max_eq_left hcx,max_eq_left (hy.trans hcx),
      max_eq_left (by linarith only [hcx,hy] : (x+y)/2≤c),max_eq_left (sub_nonpos.mpr hcx),
      min_eq_left (le_max_left _ _)]
    ring
  · have hx : c≤x := le_of_not_ge hcx
    by_cases hcy : c≤y
    · rw [max_eq_right hx,max_eq_right hcy,
        max_eq_right (by linarith only [hcy,hy] : c≤(x+y)/2),
        max_eq_left (sub_nonpos.mpr hcy),min_eq_right (le_max_left _ _)]
      ring
    · have hh : y≤c := le_of_not_ge hcy
      rw [max_eq_right hx,max_eq_left hh,max_eq_right (sub_nonneg.mpr hx),
        max_eq_right (sub_nonneg.mpr hh)]
      by_cases hm : (x+y)/2≤c
      · rw [max_eq_left hm,min_eq_left (by linarith only [hm])]
        ring
      · have hm' := le_of_not_ge hm
        rw [max_eq_right hm',min_eq_right (by linarith only [hm'])]
        ring

def shoulderGeneral (l u q t : ℝ) := (1-q)*max l t+q*max u t

lemma shoulder_general_gain {l u q t : ℝ} (hq : 0≤q) (ht : l≤t) :
    shoulderGeneral l u q t = t+max 0 (q*(u-t)) := by
  unfold shoulderGeneral
  rw [max_eq_right ht]
  rcases le_total u t with h | h
  · rw [max_eq_right h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr h))]
    ring
  · rw [max_eq_left h,max_eq_right (mul_nonneg hq (sub_nonneg.mpr h))]
    ring

theorem shoulder_general_exact {a l u q : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (l0 : 0≤l) (l1 : l≤1) (u1 : 1≤u) (q0 : 0≤q) (q1 : q≤1)
    (b1 : (1-q)*l+q*u≤1) :
    let F := fun t => t+a
    let G := shoulderGeneral l u q
    let Z := fun t : ℝ => max 1 t
    let b := (1-q)*l+q*u
    let f := q*(u-1)
    3*hF F G Z = peakH a q b f ∧
    6*(rF F G Z-hF F G Z) = peakD a q b f := by
  dsimp only
  let G := shoulderGeneral l u q
  let b := (1-q)*l+q*u
  let f := q*(u-1)
  let w := peakW a q b f
  have f0 : 0≤f := mul_nonneg q0 (sub_nonneg.mpr u1)
  have g0 : G 0=b := by
    unfold G shoulderGeneral b
    rw [max_eq_left l0,max_eq_left (by linarith only [u1])]
  have ga : G a=w := by
    have eq : (1-q)*a+q+f=(1-q)*a+q*u := by dsimp [f]; ring
    unfold w peakW
    rw [eq]
    unfold G shoulderGeneral
    rw [max_eq_left (a1.trans u1)]
    rcases le_total l a with h | h
    · rw [max_eq_right h,max_eq_right (add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr q1)) _)]
    · rw [max_eq_left h,max_eq_left (add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr q1)) _)]
  have g1 : G 1=1+f := by unfold G; rw [shoulder_general_gain q0 l1,max_eq_right f0]
  have gm : G ((1+(1+a))/2)=1+a/2+max 0 (f-q*a/2) := by
    unfold G
    rw [show (1+(1+a))/2=1+a/2 by ring,
      shoulder_general_gain q0 (by linarith only [l1,a0] : l≤1+a/2)]
    congr 2
    dsimp [f]; ring
  have gu : G (1+a)=1+a+max 0 (f-q*a) := by
    unfold G
    rw [shoulder_general_gain q0 (by linarith only [l1,a0] : l≤1+a)]
    congr 2
    dsimp [f]; ring
  have wA : w≤a+b := by
    unfold w peakW
    have E : (1-q)*a+q+f≤a+b := by
      dsimp [b,f]
      have h := mul_nonneg (sub_nonneg.mpr q1) l0
      have j := mul_nonneg q0 a0
      nlinarith only [h,j]
    exact max_le (by linarith only [a0]) E
  change 3*hF (fun t=>t+a) G (fun t=>max 1 t) = peakH a q b f ∧
    6*(rF (fun t=>t+a) G (fun t=>max 1 t)-hF (fun t=>t+a) G (fun t=>max 1 t)) = peakD a q b f
  have hb : b≤1 := b1
  unfold hF rF avgF pairF
  simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),g0,ga,
    max_eq_left a1,max_eq_left hb,g1,gm,gu]
  unfold peakH peakD
  change _ = (1+a+f/2)+(1+a/2+max 0 (f-q*a/2))+max 1 ((a+b+w)/2) ∧
    _ = max 0 (min f (q*a-f)) + min (max 0 (a+b-1)) (max 0 (1-w))
  rw [show b+a=a+b by ring]
  have Jz := peak_jensen (c:=1) wA
  have Jy := peak_jensen (c:=0) (x:=f) (y:=f-q*a) (by nlinarith only [mul_nonneg q0 a0])
  rw [max_eq_right f0,sub_zero,show 0-(f-q*a)=q*a-f by ring,
    show (f+(f-q*a))/2=f-q*a/2 by ring] at Jy
  have Eq : min f (max 0 (q*a-f))=max 0 (min f (q*a-f)) := by
    rcases le_total 0 (q*a-f) with h | h
    · rw [max_eq_right h,max_eq_right (le_min f0 h)]
    · rw [max_eq_left h,min_eq_right f0,min_eq_right (h.trans f0),max_eq_left h]
  rw [max_eq_right f0, Eq] at Jy
  constructor
  · ring
  · rw [←Jy,←Jz]
    ring

#print axioms shoulder_general_exact
end
end OrderValue
