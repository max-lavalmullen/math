import MathProofs.CorrelationGapBlockMinimumActualStability
import MathProofs.CorrelationGapBlockMinimumFiniteBridge
import MathProofs.CorrelationGapBlockFiniteSegment
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def gridProd {L:ℕ}(x:SortedGrid L):ℝ:=(toTriple x).1*(toTriple x).2.1*(toTriple x).2.2

theorem gridProd_gap {L:ℕ}(hL:0 < L)(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    (∑x,gridProb q x*gridProd x)=(expect q coverage-2/3)*(L:ℝ)^3:=by
  let z:Coeff:=⟨0,0,0,0,1⟩
  have E:=minCost_gap hL z (by norm_num [z]) q hq
  have V (v:SortedGrid L):minCost z v=gridProd v/(L:ℝ)^3:=by unfold minCost gridCost gridProd z Coeff.R poly;ring
  have G:exactGridValue L z=2/3:=by
    unfold exactGridValue z
    have H:(L:ℝ)≠ 0:=by exact_mod_cast hL.ne'
    field_simp [H] <;> ring
  simp_rw [V,←mul_div_assoc] at E
  rw [←sum_div,G] at E
  have H:(L:ℝ)^3≠ 0:=pow_ne_zero _ (by exact_mod_cast hL.ne')
  exact (div_eq_iff H).mp E

/-- A pointwise affine moment certificate bounds the expected reward. -/
theorem affine_moment_bound {L:ℕ}(p:SortedGrid L → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)
    (reward:SortedGrid L → ℝ)(k:ℝ)(a:Fin 4 → ℝ)
    (bound:∀x,reward x≤ k*gridProd x+∑i,a i*gridFeature x i):
    (∑x,p x*reward x)≤ k*(∑x,p x*gridProd x)+∑i,a i*momentVector L i:=by
  have H:=sum_le_sum (fun x (_:x∈(univ:Finset (SortedGrid L)))=>mul_le_mul_of_nonneg_left (bound x) (pn x))
  calc
    _ ≤ ∑x,p x*(k*gridProd x+∑i,a i*gridFeature x i):=H
    _ = _ :=by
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

def signReal (s:Bool):ℝ:=if s then 1 else -1

def signReward {L n:ℕ}(c:Fin n → SortedGrid L)(s:Fin n → Bool)(x:SortedGrid L):ℝ:=
  if H:∃i,x=c i then signReal (s (Classical.choose H)) else 1

theorem signReward_eval {L n:ℕ}(c:Fin n → SortedGrid L)(inj:Function.Injective c)(s:Fin n → Bool)(i:Fin n):
    signReward c s (c i)=signReal (s i):=by
  unfold signReward
  have H:∃j,c i=c j:=⟨i,rfl⟩
  rw [dif_pos H]
  have F:=Classical.choose_spec H
  rw [inj F.symm]

theorem signReward_out {L n:ℕ}(c:Fin n → SortedGrid L)(s:Fin n → Bool)(x:SortedGrid L)(out:∀i,x≠ c i):
    signReward c s x=1:=by unfold signReward;rw [dif_neg (fun H=>H.elim (fun i E=>out i E))]

theorem signReward_tv {L n:ℕ}(c:Fin n → SortedGrid L)(inj:Function.Injective c)
    (p:SortedGrid L → ℝ)(pn:∀x,0≤ p x)(w:Fin n → ℝ):
    (∀s:Fin n → Bool, (∑x,p x*signReward c s x)-(∑i,w i*signReal (s i))≤2*tvDistance p (massN c w))
    ∧ ∃s:Fin n → Bool, (∑x,p x*signReward c s x)-(∑i,w i*signReal (s i))=2*tvDistance p (massN c w):=by
  classical
  have E (s:Fin n → Bool):(∑x,p x*signReward c s x)-(∑i,w i*signReal (s i))=
      ∑x,(p x-massN c w x)*signReward c s x:=by
    rw [show (∑i,w i*signReal (s i))=∑x,massN c w x*signReward c s x by
      rw [massN_weighted_sum];simp_rw [signReward_eval c inj]]
    simp_rw [sub_mul,sum_sub_distrib]
  constructor
  · intro s
    rw [E]
    unfold tvDistance
    have M:2*((∑x,|p x-massN c w x|)/2)=∑x,|p x-massN c w x|:=by ring
    rw [M]
    apply sum_le_sum
    intro x _
    by_cases H:∃i,x=c i
    · obtain ⟨i,rfl⟩:=H
      rw [signReward_eval c inj]
      cases S:s i
      · simpa [signReal,S] using (neg_le_abs (p (c i)-massN c w (c i)))
      · simpa [signReal,S] using (le_abs_self (p (c i)-massN c w (c i)))
    · rw [signReward_out c s x (fun i h=>H ⟨i,h⟩),mul_one]
      exact le_abs_self _
  · let s:Fin n → Bool:=fun i=> decide (massN c w (c i)≤ p (c i))
    refine ⟨s,?_⟩
    rw [E]
    unfold tvDistance
    have M:2*((∑x,|p x-massN c w x|)/2)=∑x,|p x-massN c w x|:=by ring
    rw [M]
    apply sum_congr rfl
    intro x _
    by_cases H:∃i,x=c i
    · obtain ⟨i,rfl⟩:=H
      rw [signReward_eval c inj]
      by_cases W:massN c w (c i)≤ p (c i)
      · simp [s,signReal,W,abs_of_nonneg (sub_nonneg.mpr W)]
      · simp [s,signReal,W,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge W))]
    · have O:∀i,x≠ c i:=fun i h=>H ⟨i,h⟩
      rw [signReward_out c s x O,massN_outside c w x O,sub_zero,mul_one,abs_of_nonneg (pn x)]

#print axioms gridProd_gap
#print axioms affine_moment_bound
#print axioms signReward_tv
end
end MathProofs.CorrelationGapBlockGridReduction
