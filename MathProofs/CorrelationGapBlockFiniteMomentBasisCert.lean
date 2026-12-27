import MathProofs.CorrelationGapBlockFiniteMomentBasis
namespace MathProofs.FiniteMomentCompression
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α:Type*} [Fintype α] [DecidableEq α]

/-- A nonzero certified null vector excludes an independent candidate basis. -/
theorem null_excludes_basis {k:ℕ}(φ:α → Fin k → ℝ)(S:Finset α)(d:α → ℝ)
    (Z:∀j,∑i∈S,d i*φ i j=0)(N:∃i∈S,d i ≠ 0):
    ¬LinearIndepOn ℝ φ (S:Set α):=by
  apply not_linearIndepOn_finset_iff.mpr
  refine ⟨d,?_,N⟩
  ext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using Z j

/-- Two moment vectors in an independent basis determine its coefficients
uniquely, even when some candidate coefficients vanish or are negative. -/
theorem independent_moment_unique {k:ℕ}(φ:α → Fin k → ℝ)(S:Finset α)(p q:α → ℝ)
    (I:LinearIndepOn ℝ φ (S:Set α))
    (p0:∀i,i ∉ S → p i=0)(q0:∀i,i ∉ S → q i=0)
    (M:∀j,∑i,p i*φ i j=∑i,q i*φ i j):p=q:=by
  have E:∑i∈S,(p i-q i) • φ i=0:=by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have A:∑i∈S,p i*φ i j=∑i,p i*φ i j:=sum_subset (subset_univ S) (fun i _ h=>by rw [p0 i h,zero_mul])
    have B:∑i∈S,q i*φ i j=∑i,q i*φ i j:=sum_subset (subset_univ S) (fun i _ h=>by rw [q0 i h,zero_mul])
    simp_rw [sub_mul,sum_sub_distrib,A,B,M j,sub_self]
  have H:=linearIndepOn_finset_iff.mp I (fun i=>p i-q i) E
  funext i
  by_cases h:i∈S
  · exact sub_eq_zero.mp (H i h)
  · rw [p0 i h,q0 i h]

/-- A nonsingular basis certificate needs only two verified moment identities;
no trusted inverse is ever used. -/
theorem recover_affine_basis {k:ℕ}(φ:α → Fin k → ℝ)(S:Finset α)
    (p a b:α → ℝ)(m n:Fin k → ℝ)(g:ℝ)
    (I:LinearIndepOn ℝ φ (S:Set α))
    (p0:∀i,i∉S→p i=0)(a0:∀i,i∉S→a i=0)(b0:∀i,i∉S→b i=0)
    (A:∀j,∑i,a i*φ i j=m j)(B:∀j,∑i,b i*φ i j=n j)
    (P:∀j,∑i,p i*φ i j=m j*g+n j):
    p=fun i=>a i*g+b i:=by
  apply independent_moment_unique φ S p _ I p0
  · intro i h
    simp [a0 i h,b0 i h]
  · intro j
    rw [P j]
    simp_rw [add_mul,show ∀i,(a i*g)*φ i j=(a i*φ i j)*g by intro i;ring,
      sum_add_distrib,←sum_mul,A j,B j]

theorem support_zero {p:α → ℝ}{S:Finset α}(pn:∀i,0≤p i)(H:posSupport p ⊆ S):
    ∀i,i∉S→p i=0:=by
  intro i hi
  by_contra N
  exact hi (H ((mem_posSupport p i).mpr (lt_of_le_of_ne (pn i) (Ne.symm N))))

theorem positivity_lower (a b g l:ℝ)(A:0<a)(E:a*l+b=0)(P:0 ≤ a *g+b):l≤g:=by
  by_contra H
  have N:=mul_lt_mul_of_pos_left (lt_of_not_ge H) A
  linarith only [N,E,P]

theorem positivity_upper (a b g h:ℝ)(A:a<0)(E:a*h+b=0)(P:0 ≤ a *g+b):g≤h:=by
  by_contra H
  have N:=mul_lt_mul_of_neg_left (lt_of_not_ge H) A
  linarith only [N,E,P]

#print axioms null_excludes_basis
#print axioms independent_moment_unique
#print axioms recover_affine_basis
#print axioms support_zero
#print axioms positivity_lower
#print axioms positivity_upper
end
end MathProofs.FiniteMomentCompression
