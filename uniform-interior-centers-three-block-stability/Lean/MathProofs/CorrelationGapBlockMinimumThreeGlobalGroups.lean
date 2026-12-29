import MathProofs.CorrelationGapBlockMinimumThreeGlobalFaceTable
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
open MathProofs.CorrelationGapBlock
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 600000

def supportedOn (p:SortedGrid 3 → ℝ)(S:Finset Triple):Prop:=
  ∀x,0 < p x → toTriple x∈S

/-- Finite table coverage: discard every nonmaximal tight set without losing
any sharp law, and retain a witness mask for each maximal set. -/
theorem maximal_support_iff {n:ℕ}(K:Fin 151 → ℚ)(A:Fin 151 → Fin 4 → ℚ)
    (x0 x1 y0 y1:ℚ)(S:Fin n → Finset Triple)(p:SortedGrid 3 → ℝ)
    (cover:∀i,faceActive K A x0 y0 i → faceActive K A x1 y1 i → ∃f:Fin n,
        ∀a b c:Fin 4,a ≤ b → b ≤ c → faceTight K A i (a.val,b.val,c.val) → (a.val,b.val,c.val)∈S f)
    (witness:∀f:Fin n,∃i:Fin 151,faceActive K A x0 y0 i∧faceActive K A x1 y1 i∧
        ∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈S f → faceTight K A i (a.val,b.val,c.val)):
    (∃i:Fin 151,faceActive K A x0 y0 i∧faceActive K A x1 y1 i∧
      ∀x,0 < p x → faceTight K A i (toTriple x)) ↔ ∃f:Fin n,supportedOn p (S f):=by
  constructor
  · rintro ⟨i,H0,H1,T⟩
    obtain ⟨f,F⟩:=cover i H0 H1
    refine ⟨f,?_⟩
    intro x hp
    have H:=toTriple_sorted x
    have B:=toTriple_le x
    let a:Fin 4:=⟨(toTriple x).1,by omega⟩
    let b:Fin 4:=⟨(toTriple x).2.1,by omega⟩
    let c:Fin 4:=⟨(toTriple x).2.2,by omega⟩
    have ab:a ≤ b:=H.1
    have bc:b ≤ c:=H.2
    exact F a b c ab bc (T x hp)
  · rintro ⟨f,F⟩
    obtain ⟨i,H0,H1,T⟩:=witness f
    refine ⟨i,H0,H1,?_⟩
    intro x hp
    have H:=toTriple_sorted x
    have B:=toTriple_le x
    let a:Fin 4:=⟨(toTriple x).1,by omega⟩
    let b:Fin 4:=⟨(toTriple x).2.1,by omega⟩
    let c:Fin 4:=⟨(toTriple x).2.2,by omega⟩
    have ab:a ≤ b:=H.1
    have bc:b ≤ c:=H.2
    exact T a b c ab bc (F x hp)

/-- A support-restricted moment dual certifies a whole face's product range,
including its impossible intersections with a proposed profile interval. -/
theorem supported_product_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)
    (S:Finset Triple)(support:supportedOn p S)(d:ℚ)(a:Fin 4 → ℚ)(B:ℚ)
    (point:∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈S → d*(u.val:ℚ)*v.val*w.val ≤ ∑i,a i*featureQ (u.val,v.val,w.val) i)
    (bound:∑i,a i*(![1,3,5,3]:Fin 4 → ℚ) i ≤ B):
    (d:ℝ)*(∑x,p x*gridProd x) ≤ (B:ℝ):=by
  have P (x:SortedGrid 3):(p x)*((d:ℝ)*gridProd x) ≤ p x*(∑i,(a i:ℝ)*gridFeature x i):=by
    by_cases H:0 < p x
    · have S0:=toTriple_sorted x
      have B0:=toTriple_le x
      let u:Fin 4:=⟨(toTriple x).1,by omega⟩
      let v:Fin 4:=⟨(toTriple x).2.1,by omega⟩
      let w:Fin 4:=⟨(toTriple x).2.2,by omega⟩
      have uv:u ≤ v:=S0.1
      have vw:v ≤ w:=S0.2
      have Q:=point u v w uv vw (support x H)
      have T:((d*(u.val:ℚ)*v.val*w.val:ℚ):ℝ) ≤ ((∑i,a i*featureQ (u.val,v.val,w.val) i:ℚ):ℝ):=by exact_mod_cast Q
      have E:(u.val,v.val,w.val)=toTriple x:=by simp [u,v,w]
      rw [E] at T
      push_cast at T
      simp_rw [featureQ_cast] at T
      apply mul_le_mul_of_nonneg_left _ (pn x)
      unfold gridProd
      dsimp [u,v,w] at T
      linarith only [T]
    · have E:p x=0:=le_antisymm (le_of_not_gt H) (pn x)
      simp [E]
  have H:=sum_le_sum (fun x (_:x∈(univ:Finset (SortedGrid 3)))=> P x)
  have E:(∑x,p x*((d:ℝ)*gridProd x))=(d:ℝ)*(∑x,p x*gridProd x):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  have F:(∑x,p x*(∑i,(a i:ℝ)*gridFeature x i))=∑i,(a i:ℝ)*momentVector 3 i:=by
    have Z:=affine_moment_eval p mom 0 (fun i=> (a i:ℝ))
    simpa using Z
  rw [E,F,moment_cast] at H
  exact le_trans H (by exact_mod_cast bound)
/-- Complementary slackness still holds if the pointwise inequality is only
asserted on a prescribed support.  This makes endpoint face reduction exact. -/
theorem supported_affine_tight (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)
    (S:Finset Triple)(support:supportedOn p S)
    (reward:SortedGrid 3 → ℝ)(a:Fin 4 → ℝ)
    (point:∀x,toTriple x∈S → reward x ≤ ∑i,a i*gridFeature x i)
    (tight:(∑x,p x*reward x)=∑x,p x*(∑i,a i*gridFeature x i)):
    ∀x,0 < p x → reward x=∑i,a i*gridFeature x i:=by
  let d:SortedGrid 3 → ℝ:=fun x=>p x*((∑i,a i*gridFeature x i)-reward x)
  have dn (x:SortedGrid 3):0 ≤ d x:=by
    by_cases H:0 < p x
    · exact mul_nonneg (pn x) (sub_nonneg.mpr (point x (support x H)))
    · have Z:p x=0:=le_antisymm (le_of_not_gt H) (pn x)
      simp [d,Z]
  have D:(∑x,d x)=0:=by
    simp only [d,mul_sub,sum_sub_distrib,tight,sub_self]
  intro x hp
  have H:d x ≤ ∑y,d y:=Finset.single_le_sum (fun y _=>dn y) (mem_univ x)
  rw [D] at H
  have Z:d x=0:=le_antisymm H (dn x)
  have E:(∑i,a i*gridFeature x i)-reward x=0:=(mul_eq_zero.mp Z).resolve_left hp.ne'
  linarith only [E]

#print axioms supported_affine_tight
#print axioms maximal_support_iff
#print axioms supported_product_bound
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
