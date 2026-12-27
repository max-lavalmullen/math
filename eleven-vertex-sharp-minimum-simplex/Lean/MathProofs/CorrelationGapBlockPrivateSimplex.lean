import MathProofs.CorrelationGapBlockDiametralMixtures
import MathProofs.CorrelationGapBlockFiniteMomentBasisCert
import MathProofs.CorrelationGapBlockEndpointFaceExposure
namespace MathProofs.DiametralMixtures
open Finset Submodule
open MathProofs.FiniteMomentCompression
noncomputable section
set_option maxHeartbeats 600000
variable {α ι:Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

/-- A fiber whose listed vertices each possess one private coordinate is an
explicit simplex if the complement moment columns are independent and one
moment functional normalizes the private coordinates. No enumeration of
all independent supports is needed. -/
theorem private_simplex {k:ℕ}(φ:α→Fin k→ℝ)(m w:Fin k→ℝ)
    (S C:Finset α)(pivot:ι→α)(inj:Function.Injective pivot)
    (cover:∀x∈S,x∈C∨∃i,x=pivot i)
    (CI:LinearIndepOn ℝ φ (C:Set α))
    (W:ι→ℝ)(wp:∀i,0 < W i)
    (center:dotMoment w m>0)
    (zero:∀x∈C,dotMoment w (φ x)=0)
    (pivotW:∀i,dotMoment w (φ (pivot i))=W i)
    (V:ι→α→ℝ)
    (v0:∀i x,x∉S→V i x=0)
    (vm:∀i j,∑x,V i x*φ x j=m j)
    (special:∀i j,V i (pivot j)=if i=j then dotMoment w m/W j else 0)
    (p:α→ℝ)(pn:∀x,0 ≤ p x)(p0:∀x,x∉S→p x=0)
    (pm:∀j,∑x,p x*φ x j=m j):
    ∃a:ι→ℝ,(∀i,0 ≤ a i)∧∑i,a i=1∧p=mix V a∧
      ∀i,a i=p (pivot i)*W i/dotMoment w m:=by
  classical
  let a:ι→ℝ:=fun i=>p (pivot i)*W i/dotMoment w m
  have an(i:ι):0 ≤ a i:=div_nonneg (mul_nonneg (pn (pivot i)) (wp i).le) center.le
  let T:=univ.image pivot
  have E:∑x,p x*dotMoment w (φ x)=dotMoment w m:=expected_dot p φ w m pm
  have restrict:(∑x∈T,p x*dotMoment w (φ x))=∑x,p x*dotMoment w (φ x):=by
    apply sum_subset (subset_univ T)
    intro x _ notT
    by_cases H:x∈S
    · rcases cover x H with h|⟨i,rfl⟩
      · rw [zero x h,mul_zero]
      · exact False.elim (notT (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    · rw [p0 x H,zero_mul]
  have F:(∑i,p (pivot i)*W i)=dotMoment w m:=by
    rw [←E,←restrict]
    unfold T
    rw [sum_image (fun _ _ _ _ h=>inj h)]
    simp_rw [pivotW]
  have asum:∑i,a i=1:=by
    simp only [a,←sum_div,F,div_self center.ne']
  let q:=mix V a
  have eqpivot(i:ι):q (pivot i)=p (pivot i):=by
    unfold q mix
    rw [sum_eq_single i]
    · rw [special i i,if_pos rfl]
      dsimp [a]
      field_simp [center.ne', (wp i).ne'] <;> ring
    · intro j _ hj
      rw [special j i,if_neg hj,mul_zero]
    · simp
  have qm(j:Fin k):∑x,q x*φ x j=m j:=by
    unfold q mix
    simp_rw [sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc,←mul_sum,vm,←sum_mul,asum,one_mul]
  have outside(x:α)(H:x∉C):p x-q x=0:=by
    by_cases HS:x∈S
    · rcases cover x HS with K|⟨i,rfl⟩
      · exact False.elim (H K)
      · rw [eqpivot,sub_self]
    · rw [p0 x HS]
      unfold q mix
      simp [v0 _ x HS]
  have diffmom(j:Fin k):∑x,(p x-q x)*φ x j=0:=by
    simp_rw [sub_mul,sum_sub_distrib,pm j,qm j,sub_self]
  have D:(fun x=>p x-q x)=(fun _=>0):=independent_moment_unique φ C _ _ CI outside
    (fun _ _=>rfl) (fun j=>by simp [diffmom j])
  have PQ:p=q:=by funext x;exact sub_eq_zero.mp (congrFun D x)
  exact ⟨a,an,asum,PQ,fun _=>rfl⟩

#print axioms private_simplex
end
end MathProofs.DiametralMixtures
