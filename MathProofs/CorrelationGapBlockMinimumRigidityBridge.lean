import MathProofs.CorrelationGapBlockMinimumAll
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

/-- Equality in a dual bound forces mass to vanish wherever slack is strict. -/
theorem minimum_support {L:ℕ}(hL:0< L)(z:Coeff)(he:0< z.e)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    (neg:∀x:SortedGrid L,z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0)
    (eqv:expect q coverage=exactGridValue L z)
    (x:SortedGrid L)(strict:z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2< 0):
    gridProb q x=0:=by
  have HL:0<(L:ℝ):=by exact_mod_cast hL
  have heL:0< z.e*(L:ℝ)^3:=mul_pos he (pow_pos HL 3)
  have H:=gridCost_gap hL z he q hq
  rw [eqv,sub_self] at H
  have N:∀v:SortedGrid L,gridProb q v*gridCost z v≤ 0:=by
    intro v
    exact mul_nonpos_of_nonneg_of_nonpos (gridProb_nonneg q hq v)
      (div_nonpos_of_nonpos_of_nonneg (neg v) heL.le)
  by_contra E
  have p:0<gridProb q x:=lt_of_le_of_ne (gridProb_nonneg q hq x) (Ne.symm E)
  have S:gridProb q x*gridCost z x< 0:=mul_neg_of_pos_of_neg p (div_neg_of_neg_of_pos strict heL)
  have U:∑v,gridProb q v*gridCost z v≤gridProb q x*gridCost z x:=by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    have Z:∑v∈Finset.univ.erase x,gridProb q v*gridCost z v≤ 0:=by
      exact Finset.sum_nonpos (fun v _=>N v)
    linarith
  linarith

/-- Re-express a finite expectation when its mass is supported on named points. -/
theorem supported_sum {L n:ℕ}(p:SortedGrid L→ℝ)(c:Fin n→SortedGrid L)
    (inj:Function.Injective c)(support:∀x,(∀i,x≠c i)→p x=0)(f:SortedGrid L→ℝ):
    ∑x,p x*f x=∑i,p (c i)*f (c i):=by
  classical
  rw [←Finset.sum_image (g:=c) (s:=Finset.univ) (f:=fun x=>p x*f x) (by intro a _ b _ E;exact inj E)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  have H:∀i,x≠c i:=by
    intro i E
    apply hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,E.symm⟩
  rw [support x H,zero_mul]

theorem supported_moments {L n:ℕ}(p:SortedGrid L→ℝ)(c:Fin n→SortedGrid L)
    (inj:Function.Injective c)(support:∀x,(∀i,x≠c i)→p x=0)(mom:GridMoments p):
    ∀j,∑i,p (c i)*gridFeature (c i) j=momentVector L j:=by
  intro j
  rw [←supported_sum p c inj support (fun x=>gridFeature x j)]
  exact mom j

theorem moments_unique_on_basis {L:ℕ}(p:SortedGrid L→ℝ)(c:Fin 4→SortedGrid L)
    (inj:Function.Injective c)(det:(gridMatrix c).det≠ 0)(w:Fin 4→ℝ)
    (mom:GridMoments p)(wm:GridMoments (basisMass c w))
    (support:∀x,(∀i,x≠c i)→p x=0):
    p=basisMass c w:=by
  have W:Matrix.vecMul w (gridMatrix c)=momentVector L:=by
    funext j
    have H:=wm j
    rw [basisMass_weighted_sum] at H
    exact H
  have A:Matrix.vecMul (fun i=>p (c i)) (gridMatrix c)=momentVector L:=by
    funext j
    exact supported_moments p c inj support mom j
  have U:IsUnit (gridMatrix c):=(Matrix.isUnit_iff_isUnit_det (gridMatrix c)).mpr (isUnit_iff_ne_zero.mpr det)
  have E:(fun i=>p (c i))=w:=Matrix.vecMul_injective_of_isUnit U (A.trans W.symm)
  funext x
  by_cases H:∃i,x=c i
  · obtain ⟨i,rfl⟩:=H
    rw [basisMass_eval c inj w i]
    exact congrFun E i
  · have K:∀i,x≠c i:=by intro i E;exact H ⟨i,E⟩
    rw [support x K,basisMass_outside c w x K]

/-- Equality characterization from four independent contacts, permitting zero weights. -/
theorem minimum_unique_basis {L:ℕ}(hL:0< L)(z:Coeff)(he:0< z.e)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(det:(gridMatrix c).det≠ 0)(w:Fin 4→ℝ)
    (wm:GridMoments (basisMass c w))
    (neg:∀x:SortedGrid L,z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0)
    (zero:∀x:SortedGrid L,z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2=0↔∃i,x=c i)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=exactGridValue L z↔gridProb q=basisMass c w:=by
  constructor
  · intro E
    apply moments_unique_on_basis (gridProb q) c inj det w (gridProb_has_moments hL q hq) wm
    intro x out
    apply minimum_support hL z he q hq neg E x
    have Z:z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≠ 0:=by
      intro N
      obtain ⟨i,I⟩:=(zero x).mp N
      exact out i I
    exact lt_of_le_of_ne (neg x) Z
  · intro E
    have H:=gridCost_gap hL z he q hq
    rw [E,basisMass_weighted_sum] at H
    have Z:∀i,gridCost z (c i)=0:=by
      intro i
      unfold gridCost
      rw [(zero (c i)).mpr ⟨i,rfl⟩,zero_div]
    simp_rw [Z,mul_zero,sum_const_zero] at H
    linarith

#print axioms minimum_support
#print axioms supported_moments
#print axioms moments_unique_on_basis
#print axioms minimum_unique_basis
end
end MathProofs.CorrelationGapBlockGridReduction
