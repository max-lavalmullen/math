import MathProofs.DecisionDispatchPublicManyTargets
import MathProofs.DecisionDispatchPersuasionJointFinite
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {Z J:Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
/-- Enumerate the branch moment slices on one finite index, padding inactive
atoms with exact zero mass. Thus the branch constraints share the same law. -/
theorem public_many_joint_finite (p q:ℝ) (s:ℕ) (mass y:Z→J→ℝ)
    (bn:∀ b j,0 ≤ mass b j)
    (x:Z→ℝ×ℝ) (hx:∀ b,x b∈persuasionJoint p q (2*s) (mass b) (y b)):
    ∃ (I:Type) (_:Fintype I) (w t:Z→I→ℝ) (L:Z→I→Option J),
    (∀ b i,0≤w b i)∧(∀ b i,-p≤t b i)∧(∀ b i,t b i≤q)∧
    (∀ b j,persuasionRareMass (w b) (L b) j=mass b j)∧
    (∀ b j,0 < mass b j→persuasionRareMean (w b) (t b) (L b) j=y b j)∧
    (∀ b,(∑ i,w b i*(t b i)^(2*s+1))=(x b).1)∧
    (∀ b,publicManyTailCost s w t b=(x b).2):=by
  choose I inst w t L wn tl tu W Y O E using fun b:Z=>
    persuasion_joint_finite p q (2*s) (mass b) (y b) (bn b) (x b) (hx b)
  letI (b:Z):Fintype (I b):=inst b
  let w0(b:Z)(i:Σ b,I b):ℝ:=if i.1=b then w i.1 i.2 else 0
  let t0(_b:Z)(i:Σ b,I b):ℝ:=t i.1 i.2
  let L0(_b:Z)(i:Σ b,I b):Option J:=some (L i.1 i.2)
  have M(b:Z)(j:J):persuasionRareMass (w0 b) (L0 b) j=mass b j:=by
    unfold persuasionRareMass
    rw [Fintype.sum_sigma]
    simp only [w0,L0,Option.some.injEq]
    have H(c:Z):(∑ i:I c,(if c=b then w c i else 0)*(if L c i=j then 1 else 0))=
        if c=b then mass c j else 0:=by
      by_cases hc:c=b
      · simpa [hc] using W c j
      · simp [hc]
    simp_rw [H];simp
  refine ⟨Σ b,I b,inferInstance,w0,t0,L0,?_,fun b i=>tl _ _,fun b i=>tu _ _,M,?_,?_,?_⟩
  · intro b i;unfold w0;split <;> [exact wn _ _;exact le_rfl]
  · intro b j hj
    unfold persuasionRareMean
    rw [M]
    have T:(∑ i,w0 b i*(if L0 b i=some j then 1 else 0)*t0 b i)=mass b j*y b j:=by
      rw [Fintype.sum_sigma]
      simp only [w0,L0,t0,Option.some.injEq]
      have H(c:Z):(∑ i:I c,(if c=b then w c i else 0)*(if L c i=j then 1 else 0)*t c i)=
          if c=b then mass c j*y c j else 0:=by
        by_cases hc:c=b
        · simpa [hc] using Y c j
        · simp [hc]
      simp_rw [H];simp
    rw [T];exact mul_div_cancel_left₀ _ hj.ne'
  · intro b
    rw [Fintype.sum_sigma]
    simp only [w0,t0]
    have H(c:Z):(∑ i:I c,(if c=b then w c i else 0)*(t c i)^(2*s+1))=
      if c=b then (x c).1 else 0:=by
      by_cases hc:c=b
      · simpa [hc] using O c
      · simp [hc]
    simp_rw [H];simp
  · intro b
    unfold publicManyTailCost
    rw [Fintype.sum_sigma]
    simp only [w0,t0]
    have H(c:Z):(∑ i:I c,(if c=b then w c i else 0)*(t c i)^(2*s))=
      if c=b then (x c).2 else 0:=by
      by_cases hc:c=b
      · simpa [hc] using E c
      · simp [hc]
    simp_rw [H];simp
#print axioms public_many_joint_finite
end
end DecisionDispatch
