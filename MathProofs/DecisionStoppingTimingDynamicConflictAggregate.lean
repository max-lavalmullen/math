import MathProofs.DecisionStoppingTimingDynamicConflictTransport
namespace DecisionStoppingTiming.DynamicConflict
noncomputable section
open Finset

structure TransferStats where
  m : ℝ
  x : ℝ
  d : ℝ
  r0 : ℝ
  ra : ℝ
  n : ℝ
  p : ℝ

def transferStats (a x c h z w:ℝ):TransferStats :=
  if w<z then
    if 0<genRow a x c h w then ⟨a+x,x,z-w,0,0,0,z-w⟩
    else ⟨0,0,0,0,0,0,z-w⟩
  else if z<w then
    if 0<genRow a x c h w then ⟨0,0,0,0,w-z,0,0⟩
    else ⟨0,0,0,w-z,0,a+x,0⟩
  else ⟨0,0,0,0,0,0,0⟩

def localGap (a x c h z w:ℝ):ℝ:=genRow a x c h w-genRow a x c h z

theorem transferStats_spec (a x c h z w:ℝ)
    (A:0≤a) (X:0≤x) (C:0≤c) (H:0≤h ∧ h≤1/2)
    (Z:0≤z ∧ z≤a) (W:0≤w ∧ w≤a)
    (D:w<z → x≤w) (R:z<w → w≤min a x):
    let s:=transferStats a x c h z w
    0≤s.m ∧ 0≤s.x ∧ 0≤s.d ∧ 0≤s.r0 ∧ 0≤s.ra ∧ 0≤s.n ∧
    2*s.x+s.d≤s.m ∧ s.m+s.n≤a+x ∧
    s.p-s.ra-s.r0=z-w ∧ s.d≤s.p ∧
    localGap a x c h z w≤h*s.d-h*s.ra ∧
    localGap a x c h z w≤(1-2*h)*s.x-c*s.m ∧
    localGap a x c h z w≤h*s.p-h*s.ra-s.r0+c*s.n :=by
  have CM:=mul_nonneg C (add_nonneg A X)
  by_cases B:w<z
  · have L:=D B
    by_cases P:0<genRow a x c h w
    · have Q:=gen_donor_decline a x c h z w X CM H.1 L B.le Z.2
      have E:=gen_donor_level a x c h z w CM H.1 L B.le Z.2 P
      simp only [transferStats,if_pos B,if_pos P,localGap]
      refine ⟨by linarith,X,by linarith,le_rfl,le_rfl,le_rfl,by linarith [Z.2,L],by ring_nf;exact le_rfl,by ring,le_rfl,?_,E,?_⟩ <;> nlinarith only [Q]
    · have Q:localGap a x c h z w≤0:=by unfold localGap;linarith [gen_nonneg a x c h z,le_of_not_gt P]
      simp only [transferStats,if_pos B,if_neg P]
      refine ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,by norm_num,by linarith,by ring,by linarith,?_,?_,?_⟩
      · simpa using Q
      · simpa using Q
      · nlinarith only [Q,mul_nonneg H.1 (sub_nonneg.mpr B.le)]
  · by_cases B₂:z<w
    · have L:=R B₂
      by_cases P:0<genRow a x c h w
      · have Q:=gen_receiver_active a x c h z w (by linarith [H.2]) B₂.le P
        simp only [transferStats,if_neg B,if_pos B₂,if_pos P]
        refine ⟨le_rfl,le_rfl,le_rfl,le_rfl,by linarith,le_rfl,by norm_num,by linarith,by ring,le_rfl,?_,?_,?_⟩
        · unfold localGap;nlinarith only [Q]
        · unfold localGap;simpa using gen_antitone a x c h H.1 B₂.le
        · unfold localGap;nlinarith only [Q]
      · have Q:=gen_stop2 a x c h z
        have V:=gen_antitone a x c h H.1 B₂.le
        simp only [transferStats,if_neg B,if_pos B₂,if_neg P]
        refine ⟨le_rfl,le_rfl,le_rfl,by linarith,le_rfl,by linarith,by norm_num,by ring_nf;exact le_rfl,by ring,le_rfl,?_,?_,?_⟩
        · unfold localGap;linarith
        · unfold localGap;linarith
        · unfold localGap;linarith [le_of_not_gt P,L]
    · have E:z=w:=le_antisymm (le_of_not_gt B) (le_of_not_gt B₂)
      subst w
      simp [transferStats,localGap,A,X]
      linarith

theorem aggregate_algebra (g m x d r n c h:ℝ)
    (M:0≤m ∧ m≤1) (X:0≤x) (D:0≤d) (R:0≤r) (N:0≤n ∧ m+n≤1)
    (C:0≤c) (H:0≤h ∧ h≤1/2) (CAP:2*x+d≤m)
    (G0:g≤h*d) (G1:g≤h*r) (G2:g≤(1-2*h)*x-c*m)
    (G3:(1-h)*r+g≤c*n):
    g≤(3-2*Real.sqrt 2)/8:=by
  let t:=min d r
  have T:0≤t:=le_min D R
  have TD:t≤d:=min_le_left _ _
  have TR:t≤r:=min_le_right _ _
  have HN:0≤1-m:=by linarith [M.2]
  have K:0≤1-2*h:=by linarith [H.2]
  have HT:g≤h*t:=by
    rcases le_total d r with L|L
    · simpa [t,min_eq_left L] using G0
    · simpa [t,min_eq_right L] using G1
  have C1:(1-h)*t+g≤c*(1-m):=by
    have E:=mul_le_mul_of_nonneg_left TR (show 0≤1-h by linarith [H.2])
    have F:=mul_le_mul_of_nonneg_left (show n≤1-m by linarith [N.2]) C
    linarith
  have E1:=mul_le_mul_of_nonneg_right G2 HN
  have E2:=mul_le_mul_of_nonneg_right C1 M.1
  have E3:=mul_le_mul_of_nonneg_right (show 2*x+t≤m by linarith) (mul_nonneg K HN)
  have E:2*g+t*((1-2*h)*(1-m)+2*m*(1-h))≤(1-2*h)*m*(1-m):=by nlinarith only [E1,E2,E3]
  have CO:0≤(1-2*h)*(1-m)+2*m*(1-h):=by
    exact add_nonneg (mul_nonneg K HN) (mul_nonneg (mul_nonneg (by norm_num) M.1) (by linarith [H.2]))
  have E4:=mul_le_mul_of_nonneg_right E H.1
  have E5:=mul_le_mul_of_nonneg_right HT CO
  have B:(1+m)*g≤h*(1-2*h)*m*(1-m):=by nlinarith only [E4,E5]
  have U:h*(1-2*h)≤1/8:=by nlinarith [sq_nonneg (h-1/4)]
  have S:=mul_le_mul_of_nonneg_right U (mul_nonneg M.1 HN)
  have T' :=mul_le_mul_of_nonneg_left (shape m) (show 0≤(1:ℝ)/8 by norm_num)
  have W:(1+m)*g≤(1+m)*((3-2*Real.sqrt 2)/8):=by nlinarith only [B,S,T']
  exact le_of_mul_le_mul_left W (by linarith [M.1])

end
end DecisionStoppingTiming.DynamicConflict
