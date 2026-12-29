import MathProofs.CorrelationGapTwoSureAffineEqualGrid
import MathProofs.CorrelationGapDiffuseSureEqualAttainment
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

/-- Any integer/half-integer grid corner of a sufficiently small
neighborhood of the critical pair remains in the main triangle. -/
theorem grid_corner_feasible (l k u v U D:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)
    (K:200 ≤ k)(near:max |1-u-Xcrit l| |v-u-Bcrit l|<1/100)
    (HU:|U-k*u| ≤ 1)(HD:|D-k*(v-u)| ≤ 1/2):
    0 ≤ U ∧ 0 ≤ D ∧ k ≤ U+D ∧ D ≤ U/2:=by
  obtain ⟨XL,XH,BL,BH⟩:=critical_coarse_box l lo hi
  have A:=abs_lt.mp ((lt_of_le_of_lt (le_max_left _ _) near) :
      |1-u-Xcrit l|<1/100)
  have B:=abs_lt.mp ((lt_of_le_of_lt (le_max_right _ _) near) :
      |v-u-Bcrit l|<1/100)
  have UL:(818/1000:ℝ) ≤ u:=by linarith only [A.2,XH]
  have UH:u ≤ 840/1000:=by linarith only [A.1,XL]
  have DL:(377/1000:ℝ) ≤ v-u:=by linarith only [B.1,BL]
  have DH:v-u ≤ 399/1000:=by linarith only [B.2,BH]
  have KP:0 ≤ k:=by linarith
  have ULB:=mul_le_mul_of_nonneg_left UL KP
  have DLB:=mul_le_mul_of_nonneg_left DL KP
  have DHB:=mul_le_mul_of_nonneg_left DH KP
  obtain ⟨Ulo,Uhi⟩:=abs_le.mp HU
  obtain ⟨Dlo,Dhi⟩:=abs_le.mp HD
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [K,ULB,DLB,DHB,Ulo,Uhi,Dlo,Dhi]

theorem grid_actual_objective (S:Finset ι)(K:0 < S.card)(U D r:ℝ)
    (U0:0 ≤ U)(D0:0 ≤ D)(V:(S.card:ℝ) ≤ U+D)(DU:D ≤ U/2):
    0 ≤ gridObjective S.card r U D ↔
      r ≤ equalLoss S (U/(S.card:ℝ)) ((U+D)/(S.card:ℝ)):=by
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
  rw [H]
  have P:0 < countNorm S.card*(k/2+(U+D))+triangularAbove S.card D:=by
    have N:0 ≤ triangularAbove S.card D:=by
      unfold triangularAbove aboveSum
      exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>le_max_right _ _))
    exact add_pos_of_pos_of_nonneg (mul_pos (countNorm_pos _) (by linarith)) N
  rw [le_div_iff₀ P]
  unfold gridObjective
  dsimp [k] at P
  constructor <;> intro HH <;> nlinarith only [HH]

theorem equal_grid_optimum (S:Finset ι)(K:200 ≤ S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2)):
    ∃p q:ℕ,∀u v:ℝ,0 ≤ u→u ≤ v→
      equalLoss S u v ≤ equalLoss S ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ)):=by
  have K0:0 < S.card:=lt_of_lt_of_le (by norm_num) K
  let k:ℝ:=S.card
  have KP:0 < k:=by dsimp [k];exact_mod_cast K0
  have K200:200 ≤ k:=by dsimp [k];exact_mod_cast K
  obtain ⟨u,v,U0,UV,MAX⟩:=equal_loss_attained S K0 l lo hi root (M.trans_le (min_le_left _ _))
  obtain ⟨_,_,XP,X1,B0,_,_,_,_,_⟩:=critical_properties l lo.le hi.le
  have W:0 ≤ 1-Xcrit l:=by linarith
  have WZ:1-Xcrit l ≤ 1-Xcrit l+Bcrit l:=by linarith
  have HM:=MAX _ _ W WZ
  obtain ⟨U1,V,D,near⟩:=equal_loss_localize S K0 l u v (1/100) lo hi root U0 UV (by norm_num) M HM
  let U:=k*u
  let T:=k*(v-u)
  let r:=equalLoss S u v
  have U0':0 ≤ U:=mul_nonneg KP.le U0
  have T0:0 ≤ T:=mul_nonneg KP.le (sub_nonneg.mpr UV)
  have UI:U/k=u:=by dsimp [U];field_simp [ne_of_gt KP]
  have VI:(U+T)/k=v:=by dsimp [U,T];field_simp [ne_of_gt KP] <;> ring
  have G:0 ≤ gridObjective S.card r U T:=by
    have F:=grid_corner_feasible l k u v U T lo hi K200 near (by dsimp [U];simp) (by dsimp [T];simp)
    apply (grid_actual_objective S K0 U T r F.1 F.2.1 F.2.2.1 F.2.2.2).2
    rw [UI,VI]
  let p:ℕ:=⌊U⌋₊
  let q:ℕ:=⌊2*T⌋₊
  let a:=fracPart U
  let b:=fracPart (2*T)
  have A:=frac_bounds U U0'
  have B:=frac_bounds (2*T) (by positivity)
  have PA:(p:ℝ)+a=U:=floor_repr U
  have QB:((q:ℝ)+b)/2=T:=by
    have E:=floor_repr (2*T)
    change (q:ℝ)+b=2*T at E
    linarith
  have J:=grid_corner_nonneg S.card p q r a b A.1 A.2 B.1 B.2 (by rwa [PA,QB])
  have PU:|(p:ℝ)-U| ≤ 1:=by rw [abs_le];constructor <;> linarith only [PA,A.1,A.2]
  have PU':|(p:ℝ)+1-U| ≤ 1:=by rw [abs_le];constructor <;> linarith only [PA,A.1,A.2]
  have QT:|(q:ℝ)/2-T| ≤ 1/2:=by rw [abs_le];constructor <;> linarith only [QB,B.1,B.2]
  have QT':|((q:ℝ)+1)/2-T| ≤ 1/2:=by rw [abs_le];constructor <;> linarith only [QB,B.1,B.2]
  have finish (p' q':ℕ)(HP:|(p':ℝ)-U| ≤ 1)(HQ:|(q':ℝ)/2-T| ≤ 1/2)
      (J:0 ≤ gridObjective S.card r p' ((q':ℝ)/2)):
      ∀a b:ℝ,0 ≤ a→a ≤ b→equalLoss S a b ≤ equalLoss S ((p':ℝ)/k) (((p':ℝ)+(q':ℝ)/2)/k):=by
    obtain ⟨P0,Q0,H1,H2⟩:=grid_corner_feasible l k u v p' ((q':ℝ)/2) lo hi K200 near HP HQ
    have V: r ≤ equalLoss S ((p':ℝ)/k) (((p':ℝ)+(q':ℝ)/2)/k):=(grid_actual_objective S K0 p' ((q':ℝ)/2) r P0 Q0 H1 H2).1 J
    intro a b A AB
    exact (MAX a b A AB).trans V
  rcases J with J|J|J|J
  · exact ⟨p,q,finish p q PU QT J⟩
  · exact ⟨p+1,q,finish (p+1) q (by simpa using PU') QT (by simpa using J)⟩
  · exact ⟨p,q+1,finish p (q+1) PU (by simpa using QT') (by simpa using J)⟩
  · exact ⟨p+1,q+1,finish (p+1) (q+1) (by simpa using PU') (by simpa using QT') (by simpa using J)⟩

theorem equal_grid_eventual :
    ∃N:ℕ,200 ≤ N ∧ ∀(S:Finset ι),N ≤ S.card→
      ∃p q:ℕ,∀u v:ℝ,0 ≤ u→u ≤ v→
        equalLoss S u v ≤ equalLoss S ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ)):=by
  obtain ⟨l,lo,hi,root⟩:=root_exists
  let ε:ℝ:=min (outsideGap l) (strongGap l*(1/100)^2)
  have E:0 < ε:=lt_min (outside_gap_positive l lo hi) (mul_pos (strong_gap_positive l lo hi) (by norm_num))
  obtain ⟨n,HN⟩:=exists_nat_gt (16/ε^2)
  let N:=max 200 n
  have NN:200 ≤ N:=le_max_left _ _
  refine ⟨N,NN,?_⟩
  intro S SN
  have K:200 ≤ S.card:=NN.trans SN
  have KP:0 < (S.card:ℝ):=by exact_mod_cast (show 0 < S.card by omega)
  have NR:(n:ℝ) ≤ (S.card:ℝ):=by exact_mod_cast ((le_max_right 200 n).trans SN)
  have E2:0 < ε^2:=by positivity
  have B:16 < (S.card:ℝ)*ε^2:=(div_lt_iff₀ E2).1 (HN.trans_le NR)
  have A:16/(S.card:ℝ) < ε^2:=(div_lt_iff₀ KP).2 (by simpa [mul_comm] using B)
  have Q:(Real.sqrt (1/(S.card:ℝ)))^2=1/(S.card:ℝ):=Real.sq_sqrt (by positivity)
  have M:4*Real.sqrt (1/(S.card:ℝ)) < ε:=by
    by_contra Z
    have U:=mul_nonneg (sub_nonneg.mpr (le_of_not_gt Z)) (show 0 ≤ 4*Real.sqrt (1/(S.card:ℝ))+ε by positivity)
    have A':16*(1/(S.card:ℝ)) < ε^2:=by simpa [div_eq_mul_inv] using A
    nlinarith only [U,Q,A']
  exact equal_grid_optimum S K l lo hi root M

#print axioms equal_grid_eventual
#print axioms grid_corner_feasible
#print axioms grid_actual_objective
#print axioms equal_grid_optimum
end
end MathProofs.DiffuseTwoSure
