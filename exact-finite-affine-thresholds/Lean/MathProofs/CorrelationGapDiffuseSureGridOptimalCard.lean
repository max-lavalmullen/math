import MathProofs.CorrelationGapDiffuseSureGridOptimalClose
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem close_rectangle_card (F:Finset (ℕ×ℕ))
    (H:∀a∈F,∀b∈F,a.1 ≤ b.1+1 ∧ b.1 ≤ a.1+1 ∧ a.2 ≤ b.2+1 ∧ b.2 ≤ a.2+1):
    F.card ≤ 4:=by
  classical
  by_cases E:F.Nonempty
  · let P:=F.image Prod.fst
    let Q:=F.image Prod.snd
    have PE:P.Nonempty:=E.image _
    have QE:Q.Nonempty:=E.image _
    let p:=P.min' PE
    let q:=Q.min' QE
    obtain ⟨a,A,AP⟩:=mem_image.mp (P.min'_mem PE)
    obtain ⟨b,B,BQ⟩:=mem_image.mp (Q.min'_mem QE)
    have sub:F⊆({p,p+1}:Finset ℕ) ×ˢ ({q,q+1}:Finset ℕ):=by
      intro z Z
      have pL:p ≤ z.1:=P.min'_le z.1 (mem_image.mpr ⟨z,Z,rfl⟩)
      have qL:q ≤ z.2:=Q.min'_le z.2 (mem_image.mpr ⟨z,Z,rfl⟩)
      have pU:z.1 ≤ p+1:=by change z.1 ≤ P.min' PE+1; rw [←AP];exact (H z Z a A).1
      have qU:z.2 ≤ q+1:=by change z.2 ≤ Q.min' QE+1; rw [←BQ];exact (H z Z b B).2.2.1
      apply mem_product.mpr
      simp only [mem_insert,mem_singleton]
      exact ⟨by omega,by omega⟩
    calc
      F.card ≤ (({p,p+1}:Finset ℕ) ×ˢ ({q,q+1}:Finset ℕ)).card:=card_le_card sub
      _=4:=by simp [show p≠p+1 by omega,show q≠q+1 by omega]
  · simp [not_nonempty_iff_eq_empty.mp E]

theorem actual_grid_maximizers_card (S:Finset ι)(K:1000 ≤ S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (F:Finset (ℕ×ℕ))
    (MAX:∀z∈F,∀u v:ℝ,0 ≤ u → u ≤ v → equalLoss S u v ≤ 
      equalLoss S ((z.1:ℝ)/(S.card:ℝ)) (((z.1:ℝ)+(z.2:ℝ)/2)/(S.card:ℝ))):
    F.card ≤ 4:=by
  apply close_rectangle_card
  intro a A b B
  exact actual_grid_maximizers_close S K l lo hi root M a.1 a.2 b.1 b.2 (MAX a A) (MAX b B)

#print axioms close_rectangle_card
#print axioms actual_grid_maximizers_card
end
end MathProofs.DiffuseTwoSure
