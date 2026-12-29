import MathProofs.CorrelationGapDiffuseSureEqualSharp
namespace MathProofs.DiffuseTwoSure
open Finset Set
noncomputable section
set_option maxHeartbeats 0

def equalRetentionSet (k:ℕ):Set ℝ:={r | ∃u v:ℝ,0 ≤ u ∧ u ≤ v ∧
    r=finiteRetention (range k) (fun _:ℕ=>1) u v}
def equalWorstRetention (k:ℕ):ℝ:=sInf (equalRetentionSet k)

theorem equal_worst_retention_expansion :
    ∃l C:ℝ,lambdaLower < l ∧ l < lambdaUpper ∧ objective l=0 ∧
      0 < finiteCorrection (Xcrit l) (Bcrit l) ∧ 0 ≤ C ∧
      ∃N:ℕ,0 < N ∧ ∀k:ℕ,N ≤ k→
        |equalWorstRetention k-(1-l-1/(k:ℝ)*finiteCorrection (Xcrit l) (Bcrit l))|
           ≤ C/(k:ℝ)^2:=by
  obtain ⟨l,C,lo,hi,R,C0,N,NP,H⟩:=equal_loss_eventual_asymptotic (ι:=ℕ)
  refine ⟨l,C,lo,hi,R,sharp_correction_pos l lo hi R,C0,N,NP,?_⟩
  intro k NK
  have K:0 < k:=NP.trans_le NK
  have KP:0 < (k:ℝ):=by exact_mod_cast K
  have HK:N ≤ (range k).card:=by simpa using NK
  obtain ⟨ALL,⟨u,v,U0,UV,W⟩⟩:=H (range k) HK
  simp only [card_range] at ALL W
  let r:=1-l-1/(k:ℝ)*finiteCorrection (Xcrit l) (Bcrit l)
  let e:=C/(k:ℝ)^2
  have LOWER:∀q∈equalRetentionSet k,r-e ≤ q:=by
    intro q hq
    obtain ⟨a,b,A,AB,E⟩:=hq
    have A0:0 ≤ a/(k:ℝ):=div_nonneg A KP.le
    have AB':a/(k:ℝ) ≤ b/(k:ℝ):=div_le_div_of_nonneg_right AB KP.le
    have G:=ALL (a/k) (b/k) A0 AB'
    unfold equalLoss at G
    simp only [card_range] at G
    have EA:(k:ℝ)*(a/k)=a:=by field_simp [ne_of_gt KP]
    have EB:(k:ℝ)*(b/k)=b:=by field_simp [ne_of_gt KP]
    rw [EA,EB] at G
    dsimp [r,e];linarith only [G,E]
  have NE:(equalRetentionSet k).Nonempty:=⟨finiteRetention (range k) (fun _:ℕ=>1) 0 0,0,0,le_rfl,le_rfl,rfl⟩
  have LB:BddBelow (equalRetentionSet k):=⟨r-e,LOWER⟩
  have L:r-e ≤ equalWorstRetention k:=le_csInf NE LOWER
  have W':finiteRetention (range k) (fun _:ℕ=>1) ((k:ℝ)*u) ((k:ℝ)*v) ≤ r+e:=by
    unfold equalLoss at W
    simp only [card_range] at W
    dsimp [r,e];linarith only [W]
  have M:finiteRetention (range k) (fun _:ℕ=>1) ((k:ℝ)*u) ((k:ℝ)*v)∈equalRetentionSet k:=
    ⟨_,_,mul_nonneg KP.le U0,mul_le_mul_of_nonneg_left UV KP.le,rfl⟩
  have U:equalWorstRetention k ≤ r+e:=(csInf_le LB M).trans W'
  change |equalWorstRetention k-r| ≤ e
  exact abs_le.mpr ⟨by linarith only [L],by linarith only [U]⟩

#print axioms equal_worst_retention_expansion
end
end MathProofs.DiffuseTwoSure
