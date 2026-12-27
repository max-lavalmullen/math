import MathProofs.CorrelationGapBlockFiniteMomentCompression
namespace MathProofs.FiniteMomentCompression
open Finset
open Submodule
noncomputable section
set_option maxHeartbeats 600000
variable {α:Type*} [Fintype α] [DecidableEq α]

/-- Every independent positive support extends inside an allowed full-rank
support to a basis of exactly k moment columns. This justifies enumerating
only k-element systems, with zero weights on extra columns. -/
theorem extend_moment_basis {k:ℕ}(φ:α → Fin k → ℝ)(p:α → ℝ)(S:Finset α)
    (H:LinearIndepOn ℝ φ (↑(posSupport p):Set α))
    (sub:posSupport p ⊆ S)
    (full:span ℝ (φ '' (S:Set α))=⊤):
    ∃T:Finset α,posSupport p ⊆ T∧T ⊆ S∧T.card=k∧
      LinearIndepOn ℝ φ (T:Set α):=by
  classical
  have hs:(↑(posSupport p):Set α) ⊆ (S:Set α):=by exact_mod_cast sub
  let B:=H.extend hs
  have Bsub:B ⊆ (S:Set α):=H.extend_subset hs
  have subB:(↑(posSupport p):Set α) ⊆ B:=H.subset_extend hs
  have BI:LinearIndepOn ℝ φ B:=H.linearIndepOn_extend hs
  have BF:span ℝ (φ '' B)=⊤:=(H.span_image_extend_eq_span_image hs).trans full
  let T:=B.toFinset
  have E:(T:Set α)=B:=Set.coe_toFinset B
  have I:LinearIndepOn ℝ φ (T:Set α):=by rwa [E]
  have C:T.card=k:=by
    let v:B → (Fin k → ℝ):=fun i=>φ i
    have vi:LinearIndependent ℝ v:=BI
    have V:Set.range v=φ '' B:=by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,rfl⟩
    have K:=finrank_span_eq_card vi
    rw [V,BF,finrank_top,Module.finrank_fintype_fun_eq_card] at K
    simpa [T,Fintype.card_coe] using K.symm
  exact ⟨T,by intro i hi; exact Set.mem_toFinset.mpr (subB hi),by intro i hi; exact Bsub (Set.mem_toFinset.mp hi),C,I⟩

/-- The same extension argument works in a proper moment subspace:
a prescribed independent spanning witness fixes the size of every basis. -/
theorem extend_moment_relative_basis {k:ℕ}(φ:α → Fin k → ℝ)(p:α → ℝ)(S C:Finset α)
    (H:LinearIndepOn ℝ φ (↑(posSupport p):Set α))
    (sub:posSupport p ⊆ S)
    (CI:LinearIndepOn ℝ φ (C:Set α))
    (CF:span ℝ (φ '' (C:Set α))=span ℝ (φ '' (S:Set α))):
    ∃T:Finset α,posSupport p ⊆ T∧T ⊆ S∧T.card=C.card∧LinearIndepOn ℝ φ (T:Set α):=by
  classical
  have hs:(↑(posSupport p):Set α) ⊆ (S:Set α):=by exact_mod_cast sub
  let B:=H.extend hs
  have Bsub:B ⊆ (S:Set α):=H.extend_subset hs
  have subB:(↑(posSupport p):Set α) ⊆ B:=H.subset_extend hs
  have BI:LinearIndepOn ℝ φ B:=H.linearIndepOn_extend hs
  have BF:span ℝ (φ '' B)=span ℝ (φ '' (S:Set α)):=H.span_image_extend_eq_span_image hs
  let T:=B.toFinset
  have E:(T:Set α)=B:=Set.coe_toFinset B
  have I:LinearIndepOn ℝ φ (T:Set α):=by rwa [E]
  have F (U:Finset α)(UI:LinearIndepOn ℝ φ (U:Set α)):
      Module.finrank ℝ (span ℝ (φ '' (U:Set α)))=U.card:=by
    let v:↥(U:Set α) → (Fin k → ℝ):=fun i=>φ i
    have vi:LinearIndependent ℝ v:=UI
    have V:Set.range v=φ '' (U:Set α):=by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,rfl⟩
    have K:=finrank_span_eq_card vi
    rw [V] at K
    simpa [Fintype.card_coe] using K
  have X:span ℝ (φ '' (T:Set α))=span ℝ (φ '' (C:Set α)):=by rw [E,BF,CF]
  have count:T.card=C.card:=by rw [←F T I,←F C CI,X]
  exact ⟨T,by intro i hi; exact Set.mem_toFinset.mpr (subB hi),
    by intro i hi; exact Bsub (Set.mem_toFinset.mp hi),count,I⟩

#print axioms extend_moment_relative_basis
#print axioms extend_moment_basis
end
end MathProofs.FiniteMomentCompression
