import MathProofs.CorrelationGapTwoSureAffineEqualGridAxis
import MathProofs.CorrelationGapDiffuseSureEqualGridActual
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

def gridLossDen (k:ℕ)(U D:ℝ):ℝ:=
  countNorm k*((k:ℝ)/2+U+D)+triangularAbove k D

theorem grid_loss_den_pos (k:ℕ)(K:0 < k)(U D:ℝ)(V:(k:ℝ) ≤ U+D):
    0 < gridLossDen k U D:=by
  have KP:0 < (k:ℝ):=by exact_mod_cast K
  unfold gridLossDen
  apply add_pos_of_pos_of_nonneg (mul_pos (countNorm_pos _) (by linarith only [KP,V]))
  unfold triangularAbove aboveSum
  exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>le_max_right _ _))

theorem grid_objective_identity (S:Finset ι)(K:0 < S.card)(U D r:ℝ)
    (U0:0 ≤ U)(D0:0 ≤ D)(V:(S.card:ℝ) ≤ U+D)(DU:D ≤ U/2):
    gridObjective S.card r U D=
      gridLossDen S.card U D*(equalLoss S (U/(S.card:ℝ)) ((U+D)/(S.card:ℝ))-r):=by
  let k:ℝ:=S.card
  have KP:0 < k:=by dsimp [k];exact_mod_cast K
  have A:=total_le_hidden S (fun _:ι=>1) U (U+D)
  rw [total_one] at A
  have RP:0 < subsetRevealed S (fun _:ι=>1) U (U+D):=
    KP.trans_le (A.trans (subsetRevealed_ge_hidden S _ _ _))
  have H:equalLoss S (U/k) ((U+D)/k)=
       (subsetRevealed S (fun _:ι=>1) U (U+D)-subsetHidden S (fun _:ι=>1) U (U+D))/
         subsetRevealed S (fun _:ι=>1) U (U+D):=by
    unfold equalLoss
    rw [finiteRetention_eq]
    change 1-subsetHidden S (fun _:ι=>1) (k*(U/k)) (k*((U+D)/k))/
        subsetRevealed S (fun _:ι=>1) (k*(U/k)) (k*((U+D)/k))=_
    have EA:k*(U/k)=U:=by field_simp [ne_of_gt KP]
    have EB:k*((U+D)/k)=U+D:=by field_simp [ne_of_gt KP]
    rw [EA,EB]
    field_simp [ne_of_gt RP]
  rw [equal_main_loss S U (U+D) (by linarith) V (by linarith)] at H
  have E:U+D-U=D:=by ring
  rw [E] at H
  have POS:=grid_loss_den_pos S.card K U D V
  unfold gridLossDen at POS ⊢
  rw [H]
  unfold gridObjective
  have J:countNorm S.card*((S.card:ℝ)/2+(U+D))+triangularAbove S.card D =
    countNorm S.card*((S.card:ℝ)/2+U+D)+triangularAbove S.card D:=by ring
  rw [J]
  rw [mul_sub,←mul_div_assoc,mul_div_cancel_left₀ _ (ne_of_gt POS)]
  ring

theorem equal_loss_unit_bounds (S:Finset ι)(K:0 < S.card)(u v:ℝ):
    0 ≤ equalLoss S u v ∧ equalLoss S u v ≤ 1:=by
  let k:ℝ:=S.card
  let U:=k*u
  let V:=k*v
  have KP:0 < k:=by dsimp [k];exact_mod_cast K
  have H:=total_le_hidden S (fun _:ι=>1) U V
  rw [total_one] at H
  have A:=subsetRevealed_ge_hidden S (fun _:ι=>1) U V
  have P:0 < subsetRevealed S (fun _:ι=>1) U V:=KP.trans_le (H.trans A)
  unfold equalLoss
  rw [finiteRetention_eq]
  change 0 ≤ 1-subsetHidden S (fun _:ι=>1) U V/subsetRevealed S (fun _:ι=>1) U V ∧
    1-subsetHidden S (fun _:ι=>1) U V/subsetRevealed S (fun _:ι=>1) U V ≤ 1
  have J:subsetHidden S (fun _:ι=>1) U V/subsetRevealed S (fun _:ι=>1) U V ≤ 1:=
    (div_le_iff₀ P).2 (by simpa using A)
  have L:0 ≤ subsetHidden S (fun _:ι=>1) U V/subsetRevealed S (fun _:ι=>1) U V:=
    div_nonneg (KP.le.trans H) P.le
  exact ⟨by linarith only [J],by linarith only [L]⟩

def gridLo (k:ℕ):ℕ:=(3*k+3)/4

theorem gridLo_spec (k:ℕ):3*k ≤ 4*gridLo k:=by unfold gridLo;omega

theorem critical_grid_indices (l:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper)
    (k p q:ℕ)(K:1000 ≤ k)
    (near:max |1-(p:ℝ)/k-Xcrit l| |((p:ℝ)+(q:ℝ)/2)/k-(p:ℝ)/k-Bcrit l|<1/100):
    0 < p ∧ p < k ∧ gridLo k < q ∧ q < k:=by
  obtain ⟨XL,XH,BL,BH⟩:=critical_coarse_box l lo hi
  have K':(1000:ℝ) ≤ (k:ℝ):=by exact_mod_cast K
  have KP:0 < (k:ℝ):=by linarith
  have A:=abs_lt.mp ((lt_of_le_of_lt (le_max_left _ _) near):
      |1-(p:ℝ)/k-Xcrit l|<1/100)
  have B:=abs_lt.mp ((lt_of_le_of_lt (le_max_right _ _) near):
      |((p:ℝ)+(q:ℝ)/2)/k-(p:ℝ)/k-Bcrit l|<1/100)
  have UL:(818/1000:ℝ) ≤ (p:ℝ)/k:=by linarith only [A.2,XH]
  have UH:(p:ℝ)/k ≤ 840/1000:=by linarith only [A.1,XL]
  have EQ:((p:ℝ)+(q:ℝ)/2)/k-(p:ℝ)/k=(q:ℝ)/(2*k):=by field_simp [ne_of_gt KP];ring
  rw [EQ] at B
  have DL:(377/1000:ℝ) ≤ (q:ℝ)/(2*k):=by linarith only [B.1,BL]
  have DH:(q:ℝ)/(2*k) ≤ 399/1000:=by linarith only [B.2,BH]
  have P1:0 < (p:ℝ):=by
    have H:0 < (p:ℝ)/k:=by linarith
    simpa only [zero_mul] using (lt_div_iff₀ KP).1 H
  have P2:(p:ℝ) < (k:ℝ):=by
    have H:(p:ℝ)/k<1:=by linarith only [UH]
    simpa only [one_mul] using (div_lt_iff₀ KP).1 H
  have Q1:(377/1000:ℝ)*(2*k) ≤ (q:ℝ):=(le_div_iff₀ (by positivity:0 < (2:ℝ)*k)).1 DL
  have Q2:(q:ℝ) ≤ (399/1000:ℝ)*(2*k):=(div_le_iff₀ (by positivity:0 < (2:ℝ)*k)).1 DH
  have R1:4*gridLo k ≤ 3*k+3:=by unfold gridLo;omega
  have R2:(4:ℝ)*(gridLo k:ℝ) ≤ 3*(k:ℝ)+3:=by exact_mod_cast R1
  have QL:(gridLo k:ℝ) < (q:ℝ):=by linarith only [R2,Q1,K']
  have QH:(q:ℝ) < (k:ℝ):=by linarith only [Q2,K']
  exact ⟨by exact_mod_cast P1,by exact_mod_cast P2,by exact_mod_cast QL,by exact_mod_cast QH⟩

theorem actual_grid_threshold (S:Finset ι)(K:1000 ≤ S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (p q:ℕ)
    (MAX:∀u v:ℝ,0 ≤ u → u ≤ v → 
      equalLoss S u v ≤ equalLoss S ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ))):
    let k:=S.card
    let r:=equalLoss S ((p:ℝ)/(k:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(k:ℝ))
    0 < p ∧ p < k ∧ gridLo k < q ∧ q < k ∧
      countTri (k-p) ≤ r*countNorm k ∧ r*countNorm k ≤ countTri (k-p+1) ∧
        gapStep k q r ≤ 0 ∧ 0 ≤ gapStep k (q-1) r:=by
  dsimp only
  let k:ℝ:=S.card
  have K0:0 < S.card:=by omega
  have KP:0 < k:=by dsimp [k];exact_mod_cast K0
  have K200:200 ≤ k:=by dsimp [k];exact_mod_cast (show 200 ≤ S.card by omega)
  let u:ℝ:=(p:ℝ)/k
  let v:ℝ:=((p:ℝ)+(q:ℝ)/2)/k
  let r:=equalLoss S u v
  have U:0 ≤ u:=by dsimp [u];positivity
  have UV:u ≤ v:=by
    dsimp [u,v];apply div_le_div_of_nonneg_right _ KP.le
    have Q:0≤(q:ℝ)/2:=by positivity
    linarith only [Q]
  obtain ⟨_,_,XP,X1,B0,_,_,_,_,_⟩:=critical_properties l lo.le hi.le
  have W:0 ≤ 1-Xcrit l:=by linarith
  have WZ:1-Xcrit l ≤ 1-Xcrit l+Bcrit l:=by linarith
  have HM:=MAX _ _ W WZ
  obtain ⟨U1,V,D,near⟩:=equal_loss_localize S K0 l u v (1/100) lo hi root U UV (by norm_num) M HM
  obtain ⟨P,PH,Q,QH⟩:=critical_grid_indices l lo hi S.card p q K near
  have UC:k*u=(p:ℝ):=by dsimp [u];field_simp [ne_of_gt KP]
  have DC:k*(v-u)=(q:ℝ)/2:=by dsimp [v,u];field_simp [ne_of_gt KP] <;> ring
  have neighbor (A B:ℝ)(HA:|A-(p:ℝ)| ≤ 1)(HB:|B-(q:ℝ)/2| ≤ 1/2):
      gridObjective S.card r A B ≤ 0:=by
    have F:=grid_corner_feasible l k u v A B lo hi K200 near (by rwa [UC]) (by rwa [DC])
    rw [grid_objective_identity S K0 A B r F.1 F.2.1 F.2.2.1 F.2.2.2]
    have H:=MAX (A/k) ((A+B)/k) (div_nonneg F.1 KP.le)
      (div_le_div_of_nonneg_right (by linarith only [F.2.1]) KP.le)
    exact mul_nonpos_of_nonneg_of_nonpos (grid_loss_den_pos S.card K0 A B F.2.2.1).le (sub_nonpos.mpr H)
  have F:=grid_corner_feasible l k u v p ((q:ℝ)/2) lo hi K200 near (by rw [UC];simp) (by rw [DC];simp)
  have Z:gridObjective S.card r p ((q:ℝ)/2)=0:=by
    rw [grid_objective_identity S K0 p ((q:ℝ)/2) r F.1 F.2.1 F.2.2.1 F.2.2.2]
    change gridLossDen S.card p ((q:ℝ)/2)*(r-r)=0
    ring
  have p1:((p-1:ℕ):ℝ)+1=(p:ℝ):=by exact_mod_cast (show p-1+1=p by omega)
  have q1:((q-1:ℕ):ℝ)+1=(q:ℝ):=by exact_mod_cast (show q-1+1=q by omega)
  have PL:=neighbor ((p-1:ℕ):ℝ) ((q:ℝ)/2) (by rw [abs_le];constructor <;> linarith only [p1]) (by simp)
  have PR:=neighbor ((p:ℝ)+1) ((q:ℝ)/2) (by simp) (by simp)
  have QL:=neighbor p (((q-1:ℕ):ℝ)/2) (by simp) (by rw [abs_le];constructor <;> linarith only [q1])
  have QR:=neighbor p (((q:ℝ)+1)/2) (by simp) (by rw [abs_le];constructor <;> ring_nf <;> norm_num)
  have A:=lower_neighbor_threshold S.card p P PH.le r ((q:ℝ)/2) (PL.trans_eq Z.symm) (PR.trans_eq Z.symm)
  have B:=gap_neighbor_threshold S.card q (by omega) QH.le r p (QL.trans_eq Z.symm) (QR.trans_eq Z.symm)
  exact ⟨P,PH,Q,QH,A.1,A.2,B.1,B.2⟩

/-- Exact two-threshold test for a feasible point of the critical
lattice rectangle. The true global maximum lies in that rectangle. -/
theorem actual_grid_threshold_sufficient (S:Finset ι)(K:1000 ≤ S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (p q:ℕ)(P:0 < p)(PH:p < S.card)(Q:gridLo S.card < q)(QH:q < S.card)
    (V:(S.card:ℝ) ≤ (p:ℝ)+(q:ℝ)/2)(DU:(q:ℝ)/2 ≤ (p:ℝ)/2)
    (r:ℝ)(R:r=equalLoss S ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ)))
    (left:countTri (S.card-p) ≤ r*countNorm S.card)
    (right:r*countNorm S.card ≤ countTri (S.card-p+1))
    (low:gapStep S.card q r ≤ 0)(high:0 ≤ gapStep S.card (q-1) r):
    ∀u v:ℝ,0 ≤ u → u ≤ v → equalLoss S u v ≤ r:=by
  have K0:0 < S.card:=by omega
  have K200:200 ≤ S.card:=by omega
  have A:=equal_loss_unit_bounds S K0 ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ))
  rw [←R] at A
  obtain ⟨a,b,MAX⟩:=equal_grid_optimum S K200 l lo hi root M
  have B:=actual_grid_threshold S K l lo hi root M a b MAX
  dsimp only at B
  obtain ⟨AP,AH,BP,BH,_,_,_,_⟩:=B
  have Z:gridObjective S.card r p ((q:ℝ)/2)=0:=by
    rw [grid_objective_identity S K0 p ((q:ℝ)/2) r (by positivity) (by positivity) V DU,←R,sub_self,mul_zero]
  have J:=grid_rectangle_max S.card (gridLo S.card) p q (gridLo_spec _)
    P PH Q QH r A.1 A.2 left right low high a b AH.le BP.le BH.le
  rw [Z] at J
  let k:ℝ:=S.card
  have KP:0 < k:=by dsimp [k];exact_mod_cast K0
  let u:= (a:ℝ)/k
  let v:= ((a:ℝ)+(b:ℝ)/2)/k
  have U:0 ≤ u:=by dsimp [u];positivity
  have UV:u ≤ v:=by
    dsimp [u,v];apply div_le_div_of_nonneg_right _ KP.le
    have H:0 ≤ (b:ℝ)/2:=by positivity
    linarith only [H]
  obtain ⟨_,_,XP,X1,B0,_,_,_,_,_⟩:=critical_properties l lo.le hi.le
  have W:0 ≤ 1-Xcrit l:=by linarith
  have WZ:1-Xcrit l ≤ 1-Xcrit l+Bcrit l:=by linarith
  have HM:=MAX _ _ W WZ
  obtain ⟨U1,V',D,near⟩:=equal_loss_localize S K0 l u v (1/100) lo hi root U UV (by norm_num) M HM
  have UC:k*u=(a:ℝ):=by dsimp [u];field_simp [ne_of_gt KP]
  have DC:k*(v-u)=(b:ℝ)/2:=by dsimp [v,u];field_simp [ne_of_gt KP] <;> ring
  have F:=grid_corner_feasible l k u v a ((b:ℝ)/2) lo hi
    (by dsimp [k];exact_mod_cast K200) near (by rw [UC];simp) (by rw [DC];simp)
  rw [grid_objective_identity S K0 a ((b:ℝ)/2) r F.1 F.2.1 F.2.2.1 F.2.2.2] at J
  have D0:=grid_loss_den_pos S.card K0 a ((b:ℝ)/2) F.2.2.1
  have O:equalLoss S u v≤r:=by
    change gridLossDen S.card a ((b:ℝ)/2)*(equalLoss S u v-r)≤0 at J
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right J D0)
  intro x y X XY
  exact (MAX x y X XY).trans O

theorem exact_grid_threshold_equivalence (S:Finset ι)(K:1000 ≤ S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (p q:ℕ)(P:0 < p)(PH:p < S.card)(Q:gridLo S.card < q)(QH:q < S.card)
    (V:(S.card:ℝ) ≤ (p:ℝ)+(q:ℝ)/2)(DU:(q:ℝ)/2 ≤ (p:ℝ)/2):
    let r:=equalLoss S ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ))
    (∀u v:ℝ,0 ≤ u → u ≤ v → equalLoss S u v ≤ r) ↔
      countTri (S.card-p) ≤ r*countNorm S.card ∧ r*countNorm S.card ≤ countTri (S.card-p+1) ∧
        gapStep S.card q r ≤ 0 ∧ 0 ≤ gapStep S.card (q-1) r:=by
  dsimp only
  constructor
  · intro H
    exact (actual_grid_threshold S K l lo hi root M p q H).2.2.2.2
  · rintro ⟨L,R,D,U⟩
    exact actual_grid_threshold_sufficient S K l lo hi root M p q P PH Q QH V DU _ rfl L R D U

#print axioms actual_grid_threshold_sufficient
#print axioms exact_grid_threshold_equivalence

#print axioms grid_objective_identity
#print axioms equal_loss_unit_bounds
#print axioms critical_grid_indices
#print axioms actual_grid_threshold
end
end MathProofs.DiffuseTwoSure
