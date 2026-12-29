import MathProofs.CorrelationGapDiffuseSureRoot
import MathProofs.CorrelationGapDiffuseSureAlgebra
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

def threshold (u v:ℝ):ℝ:=(v+Real.sqrt (v^2-2*u^2))/2
def tailLoss (u v:ℝ):ℝ:=(1-(v-u))^3/6
def reducedLoss (u v:ℝ):ℝ:=
  if v-u≤u/2 then Dnum (1-u) (v-u)/6
  else if 1+u^2/2≤v then tailLoss u v
  else Dcurved u v (threshold u v)

theorem reduced_den_pos (u v:ℝ)(V:1≤v)(D:v-u≤1):0<Rcurved u v:=by
  have P:0≤(1-(v-u))^3:=pow_nonneg (by linarith) _
  unfold Rcurved
  linarith

theorem high_loss_bound (u v:ℝ)(U0:0≤u)(U1:u≤1)(V:1≤v)(D:v-u≤1)
    (H:1+u^2/2≤v):tailLoss u v/Rcurved u v≤1/73:=by
  have Dlo:1/2≤v-u:=by nlinarith [sq_nonneg (1-u)]
  have TN:0≤1-(v-u):=by linarith
  have TU:1-(v-u)≤1/2:=by linarith
  have T: (1-(v-u))^3≤(1/2:ℝ)^3:=by gcongr
  have R:=reduced_den_pos u v V D
  apply (div_le_iff₀ R).2
  unfold tailLoss Rcurved
  linarith only [V,T]

theorem threshold_props (u v:ℝ)(U0:0≤u)(U1:u≤1)(V:1≤v)
    (A:u/2≤v-u)(B:v≤1+u^2/2):
    0<threshold u v ∧ u≤threshold u v ∧ threshold u v≤1 ∧
      (threshold u v)^2-v*threshold u v+u^2/2=0:=by
  have K:0≤v^2-2*u^2:=by
    have X:=mul_nonneg (show 0≤v-3*u/2 by linarith) (show 0≤v+3*u/2 by linarith)
    nlinarith only [X,sq_nonneg u]
  have E:(Real.sqrt (v^2-2*u^2))^2=v^2-2*u^2:=Real.sq_sqrt K
  have S:=Real.sqrt_nonneg (v^2-2*u^2)
  have SL:2*u-v≤Real.sqrt (v^2-2*u^2):=by
    by_cases H:2*u-v≤0
    · exact H.trans S
    · apply (Real.le_sqrt (le_of_not_ge H) K).2
      have X:=mul_nonneg U0 (show 0≤2*v-3*u by linarith)
      nlinarith only [X]
  have SU:Real.sqrt (v^2-2*u^2)≤2-v:=by
    apply Real.sqrt_le_iff.mpr
    constructor
    · have X:=mul_nonneg U0 (sub_nonneg.mpr U1)
      nlinarith only [B,U1,X]
    · nlinarith only [B]
  unfold threshold
  exact ⟨by linarith,by linarith,by linarith,by nlinarith only [E]⟩

theorem curved_domain_bound (u v:ℝ)(U0:0≤u)(U1:u≤1)(V:1≤v)
    (A:u/2≤v-u)(B:v<1+u^2/2):
    Dcurved u v (threshold u v)≤lambdaLower*Rcurved u v:=by
  obtain ⟨TP,TU,T1,TE⟩:=threshold_props u v U0 U1 V A B.le
  let t:=threshold u v
  let z:=u/t
  let q:=1+z^2/2
  have z0:0≤z:=div_nonneg U0 TP.le
  have z1:z≤1:=(div_le_iff₀ TP).2 (by simpa using TU)
  have UP:0<u:=by
    by_contra H
    have E:u=0:=le_antisymm (le_of_not_gt H) U0
    rw [E] at B
    norm_num at B
    linarith
  have ZP:0<z:=div_pos UP TP
  have QE:0<q-1:=by
    have X:0<z^2/2:=by positivity
    dsimp [q]
    linarith only [X]
  have ZT:z*t=u:=by dsimp [z,t]; field_simp [ne_of_gt TP]
  have QV:t*q=v:=by
    dsimp [q,z]
    field_simp [ne_of_gt TP]
    dsimp [t] at *
    have X:=congrArg (fun x:ℝ=>x*threshold u v) TE
    nlinarith only [X]
  let w:ℝ:=(v-1)/(q-1)
  have w0:0≤w:=div_nonneg (by linarith) QE.le
  have w1:w≤1:=by
    apply (div_le_iff₀ QE).2
    have QP:0≤q:=by dsimp [q];positivity
    have K:=mul_nonneg (sub_nonneg.mpr T1) QP
    dsimp [t] at QV
    nlinarith only [K,QV]
  have WV:w*(q-1)=v-1:=by dsimp [w];field_simp [ne_of_gt QE]
  have E:(1+w*z^2/2)/q=t:=by
    have QP:0<q:=by dsimp [q];positivity
    apply (div_eq_iff (ne_of_gt QP)).2
    dsimp [q] at WV QV ⊢
    linarith only [WV,QV]
  have H:=curved_bound z w z0 z1 w0 w1
  change Dcurved (z*((1+w*z^2/2)/q)) (((1+w*z^2/2)/q)*q) ((1+w*z^2/2)/q)≤
    lambdaLower*Rcurved (z*((1+w*z^2/2)/q)) (((1+w*z^2/2)/q)*q) at H
  rw [E,ZT,QV] at H
  exact H

theorem reduced_sharp (l u v:ℝ)(lo:lambdaLower<l)(hi:l<lambdaUpper)(root:objective l=0)
    (U0:0≤u)(U1:u≤1)(V:1≤v)(D:v-u≤1):
    reducedLoss u v/Rcurved u v≤l ∧
      (reducedLoss u v/Rcurved u v=l ↔ u=1-Xcrit l ∧ v=u+Bcrit l):=by
  have RP:=reduced_den_pos u v V D
  by_cases A:v-u≤u/2
  · rw [reducedLoss,if_pos A]
    have R6:Rcurved u v=Rnum (1-u) (v-u)/6:=by unfold Rcurved Rnum;ring
    have E:(Dnum (1-u) (v-u)/6)/(Rnum (1-u) (v-u)/6)=
        Dnum (1-u) (v-u)/Rnum (1-u) (v-u):=by
      have N:Rnum (1-u) (v-u) ≠ 0:=by intro K;rw [R6,K] at RP;norm_num at RP
      field_simp [N] <;> ring
    rw [R6,E]
    have M:=main_regime l lo hi root (1-u) (v-u) (by linarith) (by linarith) (by linarith)
    refine ⟨M.1,?_⟩
    rw [M.2]
    constructor
    · rintro ⟨X,Y⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨X,Y⟩
      exact ⟨by linarith,by linarith⟩
  · rw [reducedLoss,if_neg A]
    have B0:reducedLoss u v/Rcurved u v<l:=by
      rw [reducedLoss,if_neg A]
      by_cases B:1+u^2/2≤v
      · rw [if_pos B]
        exact lt_of_le_of_lt (high_loss_bound u v U0 U1 V D B) (lt_trans (by norm_num [lambdaLower]) lo)
      · rw [if_neg B]
        have H:=curved_domain_bound u v U0 U1 V (le_of_not_ge A) (lt_of_not_ge B)
        exact lt_of_le_of_lt ((div_le_iff₀ RP).2 H) lo
    have T:(if 1+u^2/2≤v then tailLoss u v else Dcurved u v (threshold u v))/Rcurved u v<l:=by
      simpa only [reducedLoss,if_neg A] using B0
    refine ⟨T.le,?_⟩
    constructor
    · intro E
      linarith
    · rintro ⟨E,F⟩
      obtain ⟨_,_,_,_,_,_,_,H,_,_⟩:=critical_properties l lo.le hi.le
      exfalso
      apply A
      linarith only [E,F,H]

#print axioms high_loss_bound
#print axioms threshold_props
#print axioms curved_domain_bound
#print axioms reduced_sharp
end
end MathProofs.DiffuseTwoSure
