import MathProofs.CorrelationGapBlockFiniteMomentBasisCert
import MathProofs.CorrelationGapBlockEndpointFaceExposure
namespace MathProofs.FiniteMomentCompression
open Finset Submodule
noncomputable section
set_option maxHeartbeats 600000
variable {α:Type*} [Fintype α] [DecidableEq α]

/-- Checked left-inverse identities establish linear independence without
trusting an external rank computation. -/
theorem rank_left_inverse {k:ℕ}(φ:α→Fin k→ℝ)(C:Finset α)(L:α→Fin k→ℝ)
    (H:∀i∈C,∀j∈C,dotMoment (L i) (φ j)=if i=j then 1 else 0):
    LinearIndepOn ℝ φ (C:Set α):=by
  classical
  apply linearIndepOn_finset_iff.mpr
  intro d Z i hi
  have E:∑j∈C,d j*dotMoment (L i) (φ j)=0:=by
    unfold dotMoment
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    have F:=congrFun Z k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at F
    simp_rw [show ∀j,d j*(L i k*φ j k)=L i k*(d j*φ j k) by intro j;ring,←mul_sum,F,mul_zero]
  have F:∑j∈C,d j*dotMoment (L i) (φ j)=d i:=by
    calc
      _=∑j∈C,if i=j then d j else 0:=by
        apply sum_congr rfl
        intro j hj
        rw [H i hi j hj]
        split_ifs <;> simp
      _=d i:=by simp [eq_comm,hi]
  rw [F] at E
  exact E

/-- Each allowed feature is an exact linear combination of the selected
columns, hence the selected independent columns span the required face. -/
theorem rank_span {k:ℕ}(φ:α→Fin k→ℝ)(C S:Finset α)(coeff:α→α→ℝ)
    (sub:C ⊆ S)(H:∀i∈S,∀j,φ i j=∑z∈C,coeff i z*φ z j):
    span ℝ (φ '' (C:Set α))=span ℝ (φ '' (S:Set α)):=by
  apply le_antisymm
  · apply span_mono
    exact Set.image_mono (by exact_mod_cast sub)
  · apply span_le.mpr
    rintro y ⟨i,hi,rfl⟩
    have I:φ i=∑z∈C,coeff i z • φ z:=by
      ext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact H i hi j
    rw [I]
    exact sum_mem (fun z hz=>smul_mem _ _ (subset_span ⟨z,hz,rfl⟩))

#print axioms rank_left_inverse
#print axioms rank_span
end
end MathProofs.FiniteMomentCompression
