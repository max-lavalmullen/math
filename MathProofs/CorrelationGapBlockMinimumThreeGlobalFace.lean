import MathProofs.CorrelationGapBlockMinimumThreeGlobalRigidityCore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
open MathProofs.CorrelationGapBlock
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 600000

/-- Exact evaluation of an affine moment expression under a feasible grid law. -/
theorem affine_moment_eval {L:ℕ}(p:SortedGrid L → ℝ)(mom:GridMoments p)(k:ℝ)(a:Fin 4 → ℝ):
    (∑x,p x*(k*gridProd x+∑j,a j*gridFeature x j))=
      k*(∑x,p x*gridProd x)+∑j,a j*momentVector L j:=by
  simp_rw [mul_add,mul_sum,show ∀x,p x*(k*gridProd x)=k*(p x*gridProd x) by intro x;ring,sum_add_distrib,←mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←mom i,mul_sum]
  apply sum_congr rfl
  intro x _
  ring

/-- Complete complementary-slackness criterion for the entire nearest-minimizer
distance, not merely for distance to one specified minimizer. -/
theorem face_iff (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)
    (K:Fin 151 → ℝ)(A:Fin 151 → Fin 4 → ℝ)(C:ℝ)
    (point:∀i x,rewardR pt (fun j=> (maskData i j:ℝ)) x ≤ K i*gridProd x+∑j,A i j*gridFeature x j)
    (line:∀i,K i*(∑x,p x*gridProd x)+∑j,A i j*momentVector 3 j ≤ C+(endData i:ℝ)):
    (∀t:ℝ,0 ≤ t → t ≤ 1/6 → C/2 ≤ tvDistance p (massN pt (weight t))) ↔ ∃i:Fin 151,
        K i*(∑x,p x*gridProd x)+∑j,A i j*momentVector 3 j=C+(endData i:ℝ) ∧
        ∀x,0 < p x → rewardR pt (fun j=> (maskData i j:ℝ)) x=K i*gridProd x+∑j,A i j*gridFeature x j:=by
  have B (i:Fin 151): (∑x,p x*rewardR pt (fun j=> (maskData i j:ℝ)) x) ≤ K i*(∑x,p x*gridProd x)+∑j,A i j*momentVector 3 j :=
    affine_moment_bound p pn mom _ _ _ (point i)
  constructor
  · intro lower
    obtain ⟨i,T⟩:=tight_mask_required p pn mom C (fun i=> le_trans (B i) (line i)) lower
    have H:K i*(∑x,p x*gridProd x)+∑j,A i j*momentVector 3 j=C+(endData i:ℝ):=by
      linarith only [B i,line i,T]
    refine ⟨i,H,?_⟩
    apply affine_tight_support p pn _ _ _ (point i)
    rw [affine_moment_eval p mom,H,T]
  · rintro ⟨i,H,F⟩
    apply tight_mask_suffices p C i (mask_abs_bound i) (mask_family_bound i)
    have E:(∑x,p x*rewardR pt (fun j=> (maskData i j:ℝ)) x)=
        ∑x,p x*(K i*gridProd x+∑j,A i j*gridFeature x j):=by
      apply sum_congr rfl
      intro x _
      by_cases Z:0 < p x
      · rw [F x Z]
      · have Z':p x=0:=le_antisymm (le_of_not_gt Z) (pn x)
        simp [Z']
    rw [E,affine_moment_eval p mom,H]

/-- Passing between the rational tight set and the actual sorted-count law
introduces no relaxation in the contact or moment score. -/
theorem rational_face_point_eq (s:Fin 5 → ℚ)(k:ℚ)(a:Fin 4 → ℚ)(x:SortedGrid 3):
    rewardR pt (fun i=> (s i:ℝ)) x=(k:ℝ)*gridProd x+∑i,(a i:ℝ)*gridFeature x i ↔ rewardQ roots s (toTriple x)=k*((toTriple x).1:ℚ)*(toTriple x).2.1*(toTriple x).2.2+∑i,a i*featureQ (toTriple x) i:=by
  have E:=rewardQ_cast pt FiniteMinimum3.point_inj roots (by intro j;simp [pt,FiniteMinimum3.point,roots,toTriple_tripleToGrid]) s x
  rw [←E]
  have F:((k*((toTriple x).1:ℚ)*(toTriple x).2.1*(toTriple x).2.2+∑i,a i*featureQ (toTriple x) i:ℚ):ℝ)=
      (k:ℝ)*gridProd x+∑i,(a i:ℝ)*gridFeature x i:=by
    push_cast
    simp_rw [featureQ_cast]
    unfold gridProd
    ring
  rw [←F]
  constructor <;> intro H <;> exact_mod_cast H

#print axioms affine_moment_eval
#print axioms face_iff
#print axioms rational_face_point_eq
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
