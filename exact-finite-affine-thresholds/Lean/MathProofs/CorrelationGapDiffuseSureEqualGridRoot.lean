import MathProofs.CorrelationGapDiffuseSureEqualGridThresholdActual
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem grid_den_pos_unrestricted (k:ℕ)(K:0 < k)(U D:ℝ)(U0:0 ≤ U)(D0:0 ≤ D):
    0 < gridLossDen k U D:=by
  have KP:0 < (k:ℝ):=by exact_mod_cast K
  unfold gridLossDen
  apply add_pos_of_pos_of_nonneg (mul_pos (countNorm_pos _) (by linarith only [KP,U0,D0]))
  unfold triangularAbove aboveSum
  exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>le_max_right _ _))

theorem grid_objective_parameter_difference (k:ℕ)(r s U D:ℝ):
    gridObjective k r U D-gridObjective k s U D=(s-r)*gridLossDen k U D:=by
  unfold gridObjective gridLossDen
  ring

/-- The exact maximum signed objective over the rectangular search
lattice has a unique zero, even though the search rectangle includes
points outside the main feasible triangle. -/
theorem grid_signed_root (S:Finset ι)(K:1000 ≤ S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2)):
    ∃p q:ℕ,∃rstar:ℝ,
      p ≤ S.card ∧ gridLo S.card ≤ q ∧ q ≤ S.card ∧ 0 ≤ rstar ∧ rstar ≤ 1 ∧
      rstar=equalLoss S ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ)) ∧
      (∀u v:ℝ,0 ≤ u → u ≤ v → equalLoss S u v ≤ rstar) ∧
      gridObjective S.card rstar p ((q:ℝ)/2)=0 ∧
      (∀s:ℝ,(∃a b:ℕ,a ≤ S.card∧gridLo S.card ≤ b∧b ≤ S.card∧0 < gridObjective S.card s a ((b:ℝ)/2))↔s < rstar) ∧
      (∀s:ℝ,(∃a b:ℕ,a ≤ S.card∧gridLo S.card ≤ b∧b ≤ S.card∧0 ≤ gridObjective S.card s a ((b:ℝ)/2))↔s ≤ rstar):=by
  have K0:0 < S.card:=by omega
  have K200:200 ≤ S.card:=by omega
  let k:ℝ:=S.card
  have KP:0 < k:=by dsimp [k];exact_mod_cast K0
  obtain ⟨p,q,MAX⟩:=equal_grid_optimum S K200 l lo hi root M
  let rstar:=equalLoss S ((p:ℝ)/k) (((p:ℝ)+(q:ℝ)/2)/k)
  have R:=equal_loss_unit_bounds S K0 ((p:ℝ)/k) (((p:ℝ)+(q:ℝ)/2)/k)
  change 0 ≤ rstar∧rstar ≤ 1 at R
  have H:=actual_grid_threshold S K l lo hi root M p q MAX
  dsimp only at H
  change 0 < p∧p < S.card∧gridLo S.card < q∧q < S.card∧
    countTri (S.card-p) ≤ rstar*countNorm S.card∧rstar*countNorm S.card ≤ countTri (S.card-p+1)∧
    gapStep S.card q rstar ≤ 0∧0 ≤ gapStep S.card (q-1) rstar at H
  obtain ⟨P,PH,Q,QH,L,U,G,J⟩:=H
  have Rect:=grid_rectangle_max S.card (gridLo S.card) p q (gridLo_spec _) P PH Q QH rstar R.1 R.2 L U G J
  let u:ℝ:=(p:ℝ)/k
  let v:ℝ:=((p:ℝ)+(q:ℝ)/2)/k
  have U0:0 ≤ u:=by dsimp [u];positivity
  have UV:u ≤ v:=by
    dsimp [u,v]
    apply div_le_div_of_nonneg_right _ KP.le
    have H:0 ≤ (q:ℝ)/2:=by positivity
    linarith only [H]
  obtain ⟨_,_,XP,X1,B0,_,_,_,_,_⟩:=critical_properties l lo.le hi.le
  have W:0 ≤ 1-Xcrit l:=by linarith
  have WZ:1-Xcrit l ≤ 1-Xcrit l+Bcrit l:=by linarith
  have HM:=MAX _ _ W WZ
  obtain ⟨U1,V,D,near⟩:=equal_loss_localize S K0 l u v (1/100) lo hi root U0 UV (by norm_num) M HM
  have UC:k*u=(p:ℝ):=by dsimp [u];field_simp [ne_of_gt KP]
  have DC:k*(v-u)=(q:ℝ)/2:=by dsimp [v,u];field_simp [ne_of_gt KP] <;> ring
  have F:=grid_corner_feasible l k u v p ((q:ℝ)/2) lo hi (by dsimp [k];exact_mod_cast K200) near (by rw [UC];simp) (by rw [DC];simp)
  have Z:gridObjective S.card rstar p ((q:ℝ)/2)=0:=by
    rw [grid_objective_identity S K0 p ((q:ℝ)/2) rstar F.1 F.2.1 F.2.2.1 F.2.2.2]
    change gridLossDen S.card p ((q:ℝ)/2)*(rstar-rstar)=0
    ring
  have MAXR:∀a b:ℕ,a ≤ S.card → gridLo S.card ≤ b → b ≤ S.card → gridObjective S.card rstar a ((b:ℝ)/2) ≤ 0:=by
    intro a b A B C
    rw [←Z]
    exact Rect a b A B C
  refine ⟨p,q,rstar,PH.le,Q.le,QH.le,R.1,R.2,rfl,MAX,Z,?_,?_⟩
  · intro s
    constructor
    · rintro ⟨a,b,A,B,C,HS⟩
      by_contra N
      have P:=grid_den_pos_unrestricted S.card K0 a ((b:ℝ)/2) (by positivity) (by positivity)
      have T:=grid_objective_parameter_difference S.card s rstar a ((b:ℝ)/2)
      linarith only [T,MAXR a b A B C,HS,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt N)) P.le]
    · intro H
      have P:=grid_den_pos_unrestricted S.card K0 p ((q:ℝ)/2) (by positivity) (by positivity)
      have T:=grid_objective_parameter_difference S.card s rstar p ((q:ℝ)/2)
      exact ⟨p,q,PH.le,Q.le,QH.le,by linarith only [Z,T,mul_pos (sub_pos.mpr H) P]⟩
  · intro s
    constructor
    · rintro ⟨a,b,A,B,C,HS⟩
      by_contra N
      have P:=grid_den_pos_unrestricted S.card K0 a ((b:ℝ)/2) (by positivity) (by positivity)
      have T:=grid_objective_parameter_difference S.card s rstar a ((b:ℝ)/2)
      have G: (rstar-s)*gridLossDen S.card a ((b:ℝ)/2) < 0:=mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge N)) P
      linarith only [T,MAXR a b A B C,HS,G]
    · intro H
      have P:=grid_den_pos_unrestricted S.card K0 p ((q:ℝ)/2) (by positivity) (by positivity)
      have T:=grid_objective_parameter_difference S.card s rstar p ((q:ℝ)/2)
      exact ⟨p,q,PH.le,Q.le,QH.le,by linarith only [Z,T,mul_nonneg (sub_nonneg.mpr H) P.le]⟩

#print axioms grid_objective_parameter_difference
#print axioms grid_signed_root
end
end MathProofs.DiffuseTwoSure
