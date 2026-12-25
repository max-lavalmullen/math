import MathProofs.OrderValueStrongAverage.CompactMultiData
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

def firstActive {n:ℕ}(k:Fin n→ℕ)(j:Fin n):Prop:=
  0<k j ∧ ∀ l:Fin n,l<j→k l=0

instance {n:ℕ}(k:Fin n→ℕ)(j:Fin n):Decidable (firstActive k j):=by
  unfold firstActive
  infer_instance

theorem firstActive_unique {n:ℕ}(k:Fin n→ℕ){i j:Fin n}
    (hi:firstActive k i)(hj:firstActive k j):i=j:=by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((Nat.ne_of_gt hi.1) (hj.2 i h))
  · exact h
  · exact False.elim ((Nat.ne_of_gt hj.1) (hi.2 j h))

theorem rank_first {m n:ℕ}(A:Fin n→Finset (Fin m))(k:Fin n→ℕ)(i:Fin m):
    multiRank A k i=∑ j,if firstActive k j then maxCoeff (A j) (k j) i else 0:=by
  unfold multiRank
  dsimp only
  split
  next e =>
    let j:Fin n:=(univ.filter (fun j=>0<k j)).min' e
    have hj:0<k j:= (mem_filter.mp (min'_mem _ e)).2
    have hj':firstActive k j:=by
      refine ⟨hj,?_⟩
      intro l hl
      by_contra hn
      have hm:l∈univ.filter (fun j=>0<k j):=mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hn⟩
      have hle:j≤l:=min'_le _ _ hm
      exact (not_lt_of_ge hle) hl
    change maxCoeff (A j) (k j) i=_
    rw [sum_eq_single j]
    · simp [hj']
    · intro l _ hl
      have hn:¬firstActive k l:=fun h=>hl (firstActive_unique k h hj')
      simp [hn]
    · simp
  next e =>
    symm
    apply sum_eq_zero
    intro j _
    have hn:¬firstActive k j:=by
      intro h
      exact e ⟨j,mem_filter.mpr ⟨mem_univ _,h.1⟩⟩
    simp [hn]

def rankMass {n:ℕ}(ext:Fin n→ℕ)(entries:List ℚ)(j:Fin n)(t:ℕ):ℚ:=
  ∑ k∈compactGrid ext,if firstActive k j ∧ k j=t then mixedBeta ext entries k else 0

def aggregateY {m n:ℕ}(A:Fin n→Finset (Fin m))(ext:Fin n→ℕ)
    (mass:Fin n→ℕ→ℚ)(i:Fin m):ℚ:=
  ∑ j,∑ t∈range (ext j),mass j t*maxCoeff (A j) t i

theorem aggregateY_eq {m n:ℕ}(A:Fin n→Finset (Fin m))(sizes ext:Fin n→ℕ)
    (bound:∀ j,ext j≤sizes j+1)(entries:List ℚ)(mass:Fin n→ℕ→ℚ)
    (hm:∀ j t,t<ext j→mass j t=rankMass ext entries j t)(i:Fin m):
    aggregateY A ext mass i=fastY A sizes (mixedBeta ext entries) i:=by
  rw [←compactY_eq A sizes ext bound entries i]
  unfold aggregateY compactY
  have E:∀ k, (if mixedBeta ext entries k=0 then 0 else mixedBeta ext entries k*multiRank A k i)
    =mixedBeta ext entries k*multiRank A k i:=by
      intro k; split <;> simp_all
  simp only [E]
  simp only [rank_first,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [rankMass] at hm
  have H: ∀ t∈range (ext j),mass j t*maxCoeff (A j) t i=
    ∑ k∈compactGrid ext, (if firstActive k j ∧ k j=t then mixedBeta ext entries k else 0)*maxCoeff (A j) t i:=by
    intro t ht
    rw [hm j t (mem_range.mp ht),sum_mul]
  rw [sum_congr rfl H,sum_comm]
  apply sum_congr rfl
  intro k hk
  by_cases ha:firstActive k j
  · simp only [ha,true_and,if_true]
    rw [sum_eq_single (k j)]
    · simp
    · intro t _ hne
      have hn:k j≠t:=Ne.symm hne
      simp [hn]
    · exact fun h => False.elim (h (mem_range.mpr ((mem_compactGrid ext k).mp hk j)))
  · simp [ha]
#print axioms aggregateY_eq
end
end StrongAverage
end HeterogeneousSure
end OrderValue
