import MathProofs.CorrelationGapDiffuseSureEqualAsymptotic
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

/-- Any normalized panel that is at least as bad as the critical witness
must eventually be in the local main-regime neighborhood. -/
theorem equal_loss_localize (S:Finset ι)(K:0 < S.card)(l u v δ:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (U0:0 ≤ u)(UV:u ≤ v)(DP:0 < δ)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*δ^2))
    (better:equalLoss S (1-Xcrit l) (1-Xcrit l+Bcrit l) ≤ equalLoss S u v):
    u ≤ 1 ∧ 1 ≤ v ∧ v-u ≤ u/2 ∧ max |1-u-Xcrit l| |v-u-Bcrit l|<δ:=by
  let w:=1-Xcrit l
  let z:=w+Bcrit l
  obtain ⟨_,_,XP,X1,B0,B1,XB,DU,_,_⟩:=critical_properties l lo.le hi.le
  have W:0 ≤ w:=by dsimp [w];linarith
  have WZ:w ≤ z:=by dsimp [z];linarith
  have E:lossRatio w z=l:=(diffuse_global_sharp l w z lo hi root W WZ).2.mpr ⟨rfl,rfl⟩
  have MW:=abs_le.mp (equal_loss_mesh S K w z)
  have MU:=abs_le.mp (equal_loss_mesh S K u v)
  have G:l-4*Real.sqrt (1/(S.card:ℝ)) ≤ lossRatio u v:=by
    change equalLoss S w z ≤ equalLoss S u v at better
    linarith only [MW.1,MU.2,E,better]
  have H:u ≤ 1 ∧ 1 ≤ v ∧ v-u ≤ u/2:=by
    by_contra N
    have Q:=diffuse_outside_bound l u v lo hi root U0 UV N
    have Z':4*Real.sqrt (1/(S.card:ℝ)) < outsideGap l:=M.trans_le (min_le_left _ _)
    linarith only [G,Q,Z']
  refine ⟨H.1,H.2.1,H.2.2,?_⟩
  rw [diffuse_main_loss_ratio u v U0 H.1 H.2.1 H.2.2] at G
  have Q:=strong_gap_bound l (1-u) (v-u) lo hi root (by linarith only [H.1])
      (by linarith only [U0]) (sub_nonneg.mpr UV) (by linarith only [H.1,H.2.2])
  by_contra N
  have R:δ ≤ max |1-u-Xcrit l| |v-u-Bcrit l| :=le_of_not_gt N
  have Z':4*Real.sqrt (1/(S.card:ℝ)) < strongGap l*δ^2:=M.trans_le (min_le_right _ _)
  have R2:δ^2 ≤ (1-u-Xcrit l)^2+(v-u-Bcrit l)^2:=by
    have G':δ^2 ≤ (max |1-u-Xcrit l| |v-u-Bcrit l|)^2:=by gcongr
    rcases le_total |1-u-Xcrit l| |v-u-Bcrit l| with T|T
    · rw [max_eq_right T,sq_abs] at G'
      nlinarith only [G',sq_nonneg (1-u-Xcrit l)]
    · rw [max_eq_left T,sq_abs] at G'
      nlinarith only [G',sq_nonneg (v-u-Bcrit l)]
  have P:=mul_le_mul_of_nonneg_left R2 (strong_gap_positive l lo hi).le
  linarith only [Q,G,P,Z']

theorem equal_loss_sharp_asymptotic (l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0):
    ∃C ε:ℝ,0 ≤ C ∧ 0 < ε ∧
      ∀(S:Finset ι),0 < S.card→4*Real.sqrt (1/(S.card:ℝ)) < ε→
        (∀u v:ℝ,0 ≤ u→u ≤ v→
          equalLoss S u v ≤ l+(1/(S.card:ℝ))*finiteCorrection (Xcrit l) (Bcrit l)+C/(S.card:ℝ)^2) ∧
        ∃u v:ℝ,0 ≤ u ∧ u ≤ v ∧
          l+(1/(S.card:ℝ))*finiteCorrection (Xcrit l) (Bcrit l)-C/(S.card:ℝ)^2 ≤ equalLoss S u v:=by
  obtain ⟨_,_,XP,X1,B0,B1,_,_,_,_⟩:=critical_properties l lo.le hi.le
  have RP:0 < R3 (Xcrit l) (Bcrit l):=by
    have P:=denom_pos (Xcrit l) (Bcrit l) XP.le X1 B0 B1
    change 0 < Rnum (Xcrit l) (Bcrit l)/6
    positivity
  obtain ⟨L,δ,L0,DP,LC⟩:=finite_correction_local_lipschitz (Xcrit l) (Bcrit l) RP
  have GP:=strong_gap_positive l lo hi
  let C:ℝ:=60200+L^2/(4*strongGap l)
  let ε:ℝ:=min (outsideGap l) (strongGap l*δ^2)
  have E:0 < ε:=lt_min (outside_gap_positive l lo hi) (mul_pos GP (by positivity))
  have C1:60200 ≤ C:=by dsimp [C];linarith only [div_nonneg (sq_nonneg L) (show 0 ≤ 4*strongGap l by positivity)]
  refine ⟨C,ε,by linarith,E,?_⟩
  intro S K M
  let w:=1-Xcrit l
  let z:=w+Bcrit l
  have W:0 ≤ w:=by dsimp [w];linarith
  have WZ:w ≤ z:=by dsimp [z];linarith
  have A:=abs_le.mp (equal_loss_witness_expansion S K l lo hi root)
  change -(60200/(S.card:ℝ)^2) ≤ equalLoss S w z-l-1/(S.card:ℝ)*finiteCorrection (Xcrit l) (Bcrit l) ∧
    equalLoss S w z-l-1/(S.card:ℝ)*finiteCorrection (Xcrit l) (Bcrit l) ≤ 60200/(S.card:ℝ)^2 at A
  have P:=div_le_div_of_nonneg_right C1 (sq_nonneg (S.card:ℝ))
  constructor
  · intro u v U0 UV
    by_cases H:equalLoss S w z ≤ equalLoss S u v
    · have Q:=equal_loss_localize S K l u v δ lo hi root U0 UV DP M H
      exact equal_loss_local S K l u v L lo hi root U0 UV Q.1 Q.2.1 Q.2.2.1 L0 (LC _ _ Q.2.2.2)
    · linarith only [le_of_not_ge H,A.2,P]
  · exact ⟨w,z,W,WZ,by linarith only [A.1,P]⟩

/-- Eventual uniform second-order sharp asymptotics, expressed by an
upper bound for every pair and an explicit matching witness. -/
theorem equal_loss_eventual_asymptotic:
    ∃l C:ℝ,lambdaLower < l ∧ l < lambdaUpper ∧ objective l=0 ∧ 0 ≤ C ∧
      ∃N:ℕ,0 < N ∧ ∀(S:Finset ι),N ≤ S.card→
        (∀u v:ℝ,0 ≤ u→u ≤ v→
          equalLoss S u v ≤ l+(1/(S.card:ℝ))*finiteCorrection (Xcrit l) (Bcrit l)+C/(S.card:ℝ)^2) ∧
        ∃u v:ℝ,0 ≤ u ∧ u ≤ v ∧
          l+(1/(S.card:ℝ))*finiteCorrection (Xcrit l) (Bcrit l)-C/(S.card:ℝ)^2 ≤ equalLoss S u v:=by
  obtain ⟨l,lo,hi,R⟩:=root_exists
  obtain ⟨C,ε,C0,E,H⟩:=equal_loss_sharp_asymptotic (ι:=ι) l lo hi R
  obtain ⟨N,HN⟩:=exists_nat_gt (16/ε^2)
  have NP:0 < N:=by
    have A:0 < (16:ℝ)/ε^2:=by positivity
    exact Nat.cast_pos.mp (A.trans HN)
  refine ⟨l,C,lo,hi,R,C0,N,NP,?_⟩
  intro S SN
  have KP:0 < S.card:=NP.trans_le SN
  have KR:0 < (S.card:ℝ):=by exact_mod_cast KP
  have NR:(N:ℝ) ≤ (S.card:ℝ):=by exact_mod_cast SN
  have E2:0 < ε^2:=by positivity
  have B:16 < (S.card:ℝ)*ε^2:=by
    have A:16/ε^2 < (S.card:ℝ):=HN.trans_le NR
    exact (div_lt_iff₀ E2).1 A
  have A:16/(S.card:ℝ) < ε^2:=(div_lt_iff₀ KR).2 (by simpa [mul_comm] using B)
  have Q:(Real.sqrt (1/(S.card:ℝ)))^2=1/(S.card:ℝ):=Real.sq_sqrt (by positivity)
  have M:4*Real.sqrt (1/(S.card:ℝ)) < ε:=by
    by_contra Z
    have U:=mul_nonneg (sub_nonneg.mpr (le_of_not_gt Z)) (show 0 ≤ 4*Real.sqrt (1/(S.card:ℝ))+ε by positivity)
    have A':16*(1/(S.card:ℝ)) < ε^2:=by simpa [div_eq_mul_inv] using A
    nlinarith only [U,Q,A']
  exact H S KP M

/-- The leading finite-cardinality loss correction is genuinely positive. -/
theorem sharp_correction_pos (l:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0):
    0 < finiteCorrection (Xcrit l) (Bcrit l):=by
  obtain ⟨XL,XH,DL,DH⟩:=critical_coarse_box l lo hi
  obtain ⟨_,_,XP,X1,D0,D1,_,_,_,_⟩:=critical_properties l lo.le hi.le
  have P:0<Rnum (Xcrit l) (Bcrit l):=denom_pos _ _ XP.le X1 D0 D1
  have PP:0<R3 (Xcrit l) (Bcrit l):=by change 0<Rnum (Xcrit l) (Bcrit l)/6;positivity
  have E:D3 (Xcrit l) (Bcrit l)/R3 (Xcrit l) (Bcrit l)=l:=by
    change (Dnum (Xcrit l) (Bcrit l)/6)/(Rnum (Xcrit l) (Bcrit l)/6)=l
    rw [div_div_div_cancel_right₀ (by norm_num: (6:ℝ)≠0)]
    apply (div_eq_iff (ne_of_gt P)).2
    unfold objective at root
    linarith only [root]
  have X2:(Xcrit l)^2 ≤ (172/1000:ℝ)^2:=by gcongr <;> positivity
  have D2h:(Bcrit l)^2 ≤ (389/1000:ℝ)^2:=by gcongr <;> positivity
  let r:ℝ:=((389/1000:ℝ)^2+4*(389/1000)-6*(170/1000)+10)/2
  have RB:R2 (Xcrit l) (Bcrit l) ≤ r:=by unfold R2 r;linarith only [D2h,DH,XL]
  have RP:0 ≤ r:=by norm_num [r]
  have LP:0 ≤ l:=by
    have P:0<lambdaLower:=by norm_num [lambdaLower]
    exact (P.trans lo).le
  have LH:l ≤ (1468/100000:ℝ):=hi.le
  have A:=mul_le_mul_of_nonneg_left RB LP
  have B:=mul_le_mul_of_nonneg_right LH RP
  unfold finiteCorrection
  rw [E]
  apply div_pos _ PP
  unfold D2
  dsimp [r] at A B
  linarith only [A,B,DL,X2,D2h]
#print axioms sharp_correction_pos
#print axioms equal_loss_localize
#print axioms equal_loss_sharp_asymptotic
#print axioms equal_loss_eventual_asymptotic
end
end MathProofs.DiffuseTwoSure
