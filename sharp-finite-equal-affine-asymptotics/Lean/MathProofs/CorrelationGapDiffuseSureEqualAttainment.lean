import MathProofs.CorrelationGapDiffuseSureEqualSharp
namespace MathProofs.DiffuseTwoSure
open Finset Set MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem eqMean_cont (m:ℕ):Continuous (eqMean m):=by
  unfold eqMean eqStage
  exact (continuous_finset_sum _ (fun j _=>by fun_prop)).div_const _

theorem eqHidden_cont (m:ℕ)(f g:ℝ×ℝ→ℝ)(F:Continuous f)(G:Continuous g):
    Continuous (fun p=>eqHidden m (f p) (g p)):=by
  unfold eqHidden
  exact F.max ((eqMean_cont m).comp G)

theorem eqRevealed_cont (m:ℕ)(f g:ℝ×ℝ→ℝ)(F:Continuous f)(G:Continuous g):
    Continuous (fun p=>eqRevealed m (f p) (g p)):=by
  unfold eqRevealed eqStage
  exact (continuous_finset_sum _ (fun j _=>by fun_prop)).div_const _

theorem equal_loss_continuous (S:Finset ι)(K:0 < S.card):Continuous (fun p:ℝ×ℝ=>equalLoss S p.1 p.2):=by
  let k:ℝ:=S.card
  let f:ℝ×ℝ→ℝ:=fun p=>k*p.1
  let g:ℝ×ℝ→ℝ:=fun p=>k*p.2
  have F:Continuous f:=by unfold f;fun_prop
  have G:Continuous g:=by unfold g;fun_prop
  have HH:Continuous (fun p=>subsetHidden S (fun _:ι=>1) (f p) (g p)):=by
    simp_rw [equal_panel_hidden]
    apply continuous_const.add
    apply Continuous.div_const
    apply continuous_finset_sum
    intro m _
    exact continuous_const.mul ((eqHidden_cont m f g F G).add (eqHidden_cont m g f G F))
  have RR:Continuous (fun p=>subsetRevealed S (fun _:ι=>1) (f p) (g p)):=by
    simp_rw [equal_panel_revealed]
    apply continuous_const.add
    apply Continuous.div_const
    apply continuous_finset_sum
    intro m _
    exact continuous_const.mul ((eqRevealed_cont m f g F G).add (eqRevealed_cont m g f G F))
  have RP:∀p:ℝ×ℝ,subsetRevealed S (fun _:ι=>1) (f p) (g p)≠0:=by
    intro p
    have A:=total_le_hidden S (fun _:ι=>1) (f p) (g p)
    rw [total_one] at A
    have P:0 < (S.card:ℝ):=by exact_mod_cast K
    exact ne_of_gt (P.trans_le (A.trans (subsetRevealed_ge_hidden S _ _ _)))
  unfold equalLoss
  simp_rw [finiteRetention_eq]
  exact continuous_const.sub (HH.div RR RP)

theorem equal_loss_attained (S:Finset ι)(K:0 < S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < outsideGap l):
    ∃u v:ℝ,0 ≤ u ∧ u ≤ v ∧ ∀a b:ℝ,0 ≤ a→a ≤ b→equalLoss S a b ≤ equalLoss S u v:=by
  obtain ⟨_,_,XP,X1,B0,B1,XB,DU,_,_⟩:=critical_properties l lo.le hi.le
  let w:=1-Xcrit l
  let z:=w+Bcrit l
  have W:0 ≤ w:=by dsimp [w];linarith
  have W1:w ≤ 1:=by dsimp [w];linarith
  have Z1:1 ≤ z:=by dsimp [z,w];linarith
  have Z2:z ≤ 2:=by dsimp [z,w];linarith
  let box:Set (ℝ×ℝ):=Icc (0,1) (1,2)
  have C:IsCompact box:=isCompact_Icc
  have IN:(w,z)∈box:=⟨⟨W,Z1⟩,⟨W1,Z2⟩⟩
  obtain ⟨p,HP,MAX⟩:=C.exists_isMaxOn ⟨(w,z),IN⟩ (equal_loss_continuous S K).continuousOn
  have P:=HP
  change ((0:ℝ) ≤ p.1 ∧ (1:ℝ) ≤ p.2) ∧ (p.1 ≤ 1 ∧ p.2 ≤ 2) at P
  refine ⟨p.1,p.2,P.1.1,by linarith only [P.1.2,P.2.1],?_⟩
  intro a b A AB
  have WW:equalLoss S w z ≤ equalLoss S p.1 p.2:=MAX IN
  by_cases H:equalLoss S a b ≤ equalLoss S w z
  · exact H.trans WW
  · have E:lossRatio w z=l:=(diffuse_global_sharp l w z lo hi root W (by dsimp [z];linarith)).2.mpr ⟨rfl,rfl⟩
    have U:=abs_le.mp (equal_loss_mesh S K w z)
    have V:=abs_le.mp (equal_loss_mesh S K a b)
    have Q:l-4*Real.sqrt (1/(S.card:ℝ)) ≤ lossRatio a b:=by
      linarith only [U.1,V.2,E,le_of_not_ge H]
    have H':a ≤ 1 ∧ 1 ≤ b ∧ b-a ≤ a/2:=by
      by_contra N
      have F:=diffuse_outside_bound l a b lo hi root A AB N
      linarith only [F,Q,M]
    have B:(a,b)∈box:=⟨⟨A,H'.2.1⟩,⟨H'.1,by linarith only [H'.1,H'.2.2]⟩⟩
    exact MAX B

#print axioms equal_loss_continuous
#print axioms equal_loss_attained
end
end MathProofs.DiffuseTwoSure
