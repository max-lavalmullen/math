import MathProofs.OrderValueStrongAverage.MultiData
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

def compactGrid {n:ℕ}(ext:Fin n→ℕ):Finset (Fin n→ℕ):=
  Fintype.piFinset (fun j=>range (ext j))

theorem mem_compactGrid {n:ℕ}(ext k:Fin n→ℕ):
    k∈compactGrid ext ↔ ∀ j,k j<ext j:=by
  simp [compactGrid,Fintype.mem_piFinset,mem_range]

theorem mem_fastGrid {n:ℕ}(sizes k:Fin n→ℕ):
    k∈fastGrid sizes ↔ ∀ j,k j≤sizes j:=by
  simp [fastGrid,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

def compactY {m n:ℕ}(A:Fin n→Finset (Fin m))(ext:Fin n→ℕ)(entries:List ℚ)(i:Fin m):ℚ:=
  ∑ k∈compactGrid ext,if mixedBeta ext entries k=0 then 0 else
    mixedBeta ext entries k*multiRank A k i

theorem compactY_eq {m n:ℕ}(A:Fin n→Finset (Fin m))(sizes ext:Fin n→ℕ)
    (bound:∀ j,ext j≤sizes j+1)(entries:List ℚ)(i:Fin m):
    compactY A ext entries i=fastY A sizes (mixedBeta ext entries) i:=by
  unfold compactY fastY
  refine sum_subset ?_ ?_
  · intro k hk
    exact (mem_fastGrid sizes k).mpr (fun j=>by
      have h:=(mem_compactGrid ext k).mp hk j
      have H:=bound j
      omega)
  · intro k hk hn
    have H:¬∀ j,k j<ext j:=fun h=>hn ((mem_compactGrid ext k).mpr h)
    simp [mixedBeta,H]

#print axioms compactY_eq
end
end StrongAverage
end HeterogeneousSure
end OrderValue
