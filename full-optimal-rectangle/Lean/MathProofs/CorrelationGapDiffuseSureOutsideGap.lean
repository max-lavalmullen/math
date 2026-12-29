import MathProofs.CorrelationGapDiffuseSureGlobalSharp
import MathProofs.CorrelationGapDiffuseSureQuadraticGap
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

theorem critical_coarse_box (l:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper):
    (170/1000:ℝ)≤Xcrit l ∧ Xcrit l≤172/1000 ∧ (387/1000:ℝ)≤Bcrit l ∧ Bcrit l≤389/1000:=by
  have L:1467/100000 < l:=lo
  have U:l < 1468/100000:=hi
  have XL:Xcrit l≤(172/1000:ℝ):=by
    unfold Xcrit
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have SL:Real.sqrt (discr l)≥(947/1000:ℝ):=by
    apply (Real.le_sqrt (by norm_num) (by unfold discr; nlinarith only [U,sq_nonneg l])).2
    unfold discr
    nlinarith only [U,sq_nonneg l]
  have SU:Real.sqrt (discr l)≤(948/1000:ℝ):=by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · unfold discr
      have V:l^2≤(1468/100000:ℝ)^2:=by
        nlinarith only [mul_nonneg (sub_nonneg.mpr U.le) (show 0≤1468/100000+l by linarith)]
      nlinarith only [L,V]
  have BL:(387/1000:ℝ)≤Bcrit l:=by
    unfold Bcrit
    apply (le_div_iff₀ (show 0 < 5-l by linarith)).2
    linarith only [U,L,SL]
  have BU:Bcrit l≤(389/1000:ℝ):=by
    unfold Bcrit
    apply (div_le_iff₀ (show 0 < 5-l by linarith)).2
    linarith only [U,L,SU]
  have XLO:(170/1000:ℝ)≤Xcrit l:=by
    unfold Xcrit
    apply (Real.le_sqrt (by norm_num) (by linarith)).2
    linarith
  exact ⟨XLO,XL,BL,BU⟩

theorem critical_strict_interior (l:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper):
    Xcrit l < Bcrit l ∧ 2*Bcrit l+Xcrit l < 1:=by
  obtain ⟨_,XL,BL,BU⟩:=critical_coarse_box l lo hi
  constructor <;> linarith only [XL,BL,BU]

def outsideGap (l:ℝ):ℝ:=
  min (l-lambdaLower) (strongGap l*min ((Xcrit l)^2) ((Bcrit l-Xcrit l)^2/2))

theorem outside_gap_positive (l:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper):
    0 < outsideGap l:=by
  obtain ⟨_,_,XP,_,_,_,_,_,_,_⟩:=critical_properties l lo.le hi.le
  have GP:=strong_gap_positive l lo hi
  have I:0 < Bcrit l-Xcrit l:=sub_pos.mpr (critical_strict_interior l lo hi).1
  unfold outsideGap
  exact lt_min (sub_pos.mpr lo) (mul_pos GP (lt_min (by positivity) (by positivity)))

def lossRatio (u v:ℝ):ℝ:=(diffuseR u v-diffuseH u v)/diffuseR u v

theorem reduced_outside_bound (l u v:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (U0:0≤u)(U1:u≤1)(V:1≤v)(D:v-u≤1)
    (outside:u=1 ∨ v=1 ∨ u/2 < v-u):
    lossRatio u v≤l-outsideGap l:=by
  have GP:=strong_gap_positive l lo hi
  have E:outsideGap l≤l-lambdaLower:=min_le_left _ _
  have G:outsideGap l≤strongGap l*min ((Xcrit l)^2) ((Bcrit l-Xcrit l)^2/2):=min_le_right _ _
  have GX:=G.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) GP.le)
  have GD:=G.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) GP.le)
  rw [lossRatio,diffuse_reduced_loss_actual u v U0 U1 V D,diffuse_revealed_reduced u v U0 U1 V D]
  by_cases H:v-u≤u/2
  · rw [reducedLoss,if_pos H]
    let x:=1-u
    let d:=v-u
    have Z:Rcurved u v=R3 x d:=by unfold Rcurved R3 x d;ring
    have J:Dnum (1-u) (v-u)/6=D3 x d:=by rfl
    rw [Z,J]
    have Q:=strong_gap_bound l x d lo hi root (by dsimp [x];linarith) (by dsimp [x];linarith)
        (by dsimp [d];linarith) (by dsimp [d];linarith)
    rcases outside with h|h|h
    · have X:x=0:=by dsimp [x];linarith
      have B:(Xcrit l)^2≤(x-Xcrit l)^2+(d-Bcrit l)^2:=by rw [X];nlinarith only [sq_nonneg (d-Bcrit l)]
      have M:=mul_le_mul_of_nonneg_left B GP.le
      linarith only [Q,GX,M]
    · have X:x=d:=by dsimp [x,d];linarith
      have B:(Bcrit l-Xcrit l)^2/2≤(x-Xcrit l)^2+(d-Bcrit l)^2:=by
        rw [←X];nlinarith only [sq_nonneg ((x-Xcrit l)+(x-Bcrit l))]
      have M:=mul_le_mul_of_nonneg_left B GP.le
      linarith only [Q,GD,M]
    · exact False.elim ((not_lt_of_ge H) h)
  · rw [reducedLoss,if_neg H]
    by_cases J:1+u^2/2≤v
    · rw [if_pos J]
      have A:=high_loss_bound u v U0 U1 V D J
      have B:(1/73:ℝ)≤lambdaLower:=by norm_num [lambdaLower]
      linarith only [A,B,E]
    · rw [if_neg J]
      have A:=curved_domain_bound u v U0 U1 V (le_of_not_ge H) (lt_of_not_ge J)
      have B:=(div_le_iff₀ (reduced_den_pos u v V D)).2 A
      linarith only [B,E]

theorem diffuse_outside_bound (l u v:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (U0:0≤u)(UV:u≤v)
    (outside:¬(u≤1 ∧ 1≤v ∧ v-u≤u/2)):
    lossRatio u v≤l-outsideGap l:=by
  have LP:0 < lambdaLower:=by norm_num [lambdaLower]
  have E:outsideGap l≤l-lambdaLower:=min_le_left _ _
  by_cases V:1≤v
  · by_cases D:1≤v-u
    · unfold lossRatio
      rw [diffuse_gap_zero_large_d u v U0 D,sub_self,zero_div]
      linarith only [E,LP]
    · have D':v-u≤1:=le_of_not_ge D
      by_cases U:u≤1
      · have H:u/2 < v-u:=lt_of_not_ge (fun H=>outside ⟨U,V,H⟩)
        exact reduced_outside_bound l u v lo hi root U0 U V D' (Or.inr (Or.inr H))
      · have U':1≤u:=le_of_not_ge U
        have W:1≤v-u+1:=by linarith
        have W':v-u+1-1≤1:=by linarith
        exact (shift_ratio_large_u u v U' UV D').1.trans
          (reduced_outside_bound l 1 (v-u+1) lo hi root (by norm_num) le_rfl W W' (Or.inl rfl))
  · by_cases P:0 < v
    · have W0:0≤u/v:=div_nonneg U0 P.le
      have W1:u/v≤1:=(div_le_iff₀ P).2 (by simpa using UV)
      exact (small_ratio_compare u v U0 UV P (le_of_not_ge V)).1.trans
        (reduced_outside_bound l (u/v) 1 lo hi root W0 W1 le_rfl (by linarith) (Or.inr (Or.inl rfl)))
    · have V0:v=0:=le_antisymm (le_of_not_gt P) (U0.trans UV)
      have UZ:u=0:=by linarith
      rw [lossRatio,UZ,V0,diffuse_zero_gap,zero_div]
      linarith only [E,LP]

#print axioms critical_strict_interior
#print axioms outside_gap_positive
#print axioms reduced_outside_bound
#print axioms diffuse_outside_bound
end
end MathProofs.DiffuseTwoSure
