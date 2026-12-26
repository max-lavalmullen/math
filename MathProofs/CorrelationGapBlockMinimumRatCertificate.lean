import MathProofs.CorrelationGapBlockMinimumFiniteStabilityCore
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def rewardQ {n:ℕ}(roots:Fin n → Triple)(s:Fin n → ℚ)(x:Triple):ℚ:=
  if ∃i,x=roots i then ∑i,if x=roots i then s i else 0 else 1

def featureQ (x:Triple):Fin 4 → ℚ:=
  ![1,(x.1:ℚ)+x.2.1+x.2.2,(x.1:ℚ)^2+(x.2.1:ℚ)^2+(x.2.2:ℚ)^2,
     (x.1:ℚ)*x.2.1+(x.2.1:ℚ)*x.2.2+(x.2.2:ℚ)*x.1]

def rationalCert {n:ℕ}(L:ℕ)(roots:Fin n → Triple)(s:Fin n → ℚ)(k:ℚ)(a:Fin 4 → ℚ):Prop:=
  ∀i j l:Fin (L+1),i≤ j → j≤ l →
    rewardQ roots s (i.val,j.val,l.val)≤ k*(i.val:ℚ)*j.val*l.val+∑b,a b*featureQ (i.val,j.val,l.val) b

instance certDecidable {n:ℕ}(L:ℕ)(roots:Fin n → Triple)(s:Fin n → ℚ)(k:ℚ)(a:Fin 4 → ℚ):
    Decidable (rationalCert L roots s k a):=by unfold rationalCert;infer_instance

noncomputable def rewardR {L n:ℕ}(c:Fin n → SortedGrid L)(s:Fin n → ℝ)(x:SortedGrid L):ℝ:=
  if H:∃i,x=c i then s (Classical.choose H) else 1

theorem rewardR_at {L n:ℕ}(c:Fin n → SortedGrid L)(inj:Function.Injective c)(s:Fin n → ℝ)(i:Fin n):
    rewardR c s (c i)=s i:=by
  unfold rewardR
  have H:∃j,c i=c j:=⟨i,rfl⟩
  rw [dif_pos H]
  have F:=Classical.choose_spec H
  rw [inj F.symm]

theorem rewardR_out {L n:ℕ}(c:Fin n → SortedGrid L)(s:Fin n → ℝ)(x:SortedGrid L)(out:∀i,x≠ c i):
    rewardR c s x=1:=by unfold rewardR;rw [dif_neg (fun H=>H.elim (fun i E=>out i E))]

theorem rewardR_sign {L n:ℕ}(c:Fin n → SortedGrid L)(s:Fin n → Bool)(x:SortedGrid L):
    rewardR c (fun i=>signReal (s i)) x=signReward c s x:=rfl

theorem rewardR_mix {L n:ℕ}(c:Fin n → SortedGrid L)(s t:Fin n → ℝ)(a b:ℝ)(ab:a+b=1)(x:SortedGrid L):
    rewardR c (fun i=>a*s i+b*t i) x=a*rewardR c s x+b*rewardR c t x:=by
  unfold rewardR
  split_ifs <;> simp [ab]

theorem rewardQ_cast {L n:ℕ}(c:Fin n → SortedGrid L)(inj:Function.Injective c)
    (roots:Fin n → Triple)(rootEq:∀i,toTriple (c i)=roots i)(s:Fin n → ℚ)(x:SortedGrid L):
    (rewardQ roots s (toTriple x):ℝ)=rewardR c (fun i=>(s i:ℝ)) x:=by
  classical
  by_cases C:∃i,x=c i
  · obtain ⟨i,rfl⟩:=C
    rw [rewardR_at c inj]
    unfold rewardQ
    have H:∃j,toTriple (c i)=roots j:=⟨i,rootEq i⟩
    rw [if_pos H]
    have E (j:Fin n):toTriple (c i)=roots j↔j=i:=by
      rw [←rootEq j,(toTriple_injective L).eq_iff,inj.eq_iff,eq_comm]
    simp_rw [E]
    simp
  · have O:∀i,x≠ c i:=fun i h=>C ⟨i,h⟩
    rw [rewardR_out c _ x O]
    unfold rewardQ
    have N:¬∃i,toTriple x=roots i:=by
      rintro ⟨i,H⟩
      apply O i
      exact (toTriple_injective L) (H.trans (rootEq i).symm)
    rw [if_neg N]
    norm_num

theorem featureQ_cast {L:ℕ}(x:SortedGrid L)(i:Fin 4):
    (featureQ (toTriple x) i:ℝ)=gridFeature x i:=by
  fin_cases i <;> simp [featureQ,gridFeature,tripleS,tripleD,tripleC] <;> push_cast <;> ring

theorem rationalCert_bound {L n:ℕ}(c:Fin n → SortedGrid L)(inj:Function.Injective c)
    (roots:Fin n → Triple)(rootEq:∀i,toTriple (c i)=roots i)
    (s:Fin n → ℚ)(k:ℚ)(a:Fin 4 → ℚ)(cert:rationalCert L roots s k a)
    (x:SortedGrid L):
    rewardR c (fun i=>(s i:ℝ)) x≤ (k:ℝ)*gridProd x+∑i,(a i:ℝ)*gridFeature x i:=by
  have S:=toTriple_sorted x
  have B:=toTriple_le x
  let i:Fin (L+1):=⟨(toTriple x).1,by omega⟩
  let j:Fin (L+1):=⟨(toTriple x).2.1,by omega⟩
  let l:Fin (L+1):=⟨(toTriple x).2.2,by omega⟩
  have ij:i≤ j:=by exact S.1
  have jl:j≤ l:=by exact S.2
  have H:=cert i j l ij jl
  have E:(i.val,j.val,l.val)=toTriple x:=by simp [i,j,l]
  have H':(rewardQ roots s (i.val,j.val,l.val):ℝ)≤
      ((k*(i.val:ℚ)*j.val*l.val+∑b,a b*featureQ (i.val,j.val,l.val) b:ℚ):ℝ):=by exact_mod_cast H
  rw [E,rewardQ_cast c inj roots rootEq] at H'
  push_cast at H'
  simp_rw [featureQ_cast] at H'
  unfold gridProd
  dsimp [i,j,l] at H'
  linarith only [H']

#print axioms rationalCert_bound
#print axioms rewardR_mix
end
end MathProofs.CorrelationGapBlockGridReduction
