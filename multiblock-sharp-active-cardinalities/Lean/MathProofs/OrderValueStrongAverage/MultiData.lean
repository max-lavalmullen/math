import MathProofs.OrderValueStrongAverage.MultiBlock
import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

/-- Executable mixed-radix index, with extents specified separately from
block sizes so that the zero tail of the adjoint can be omitted. -/
def mixedIndex {n:ℕ}(ext k:Fin n→ℕ):ℕ:=
  (List.finRange n).foldl (fun z j=>z*ext j+k j) 0

def mixedBeta {n:ℕ}(ext:Fin n→ℕ)(entries:List ℚ)(k:Fin n→ℕ):ℚ:=
  if ∀ j,k j<ext j then entries.getD (mixedIndex ext k) 0 else 0

def mixedChoice {n:ℕ}(ext:Fin n→ℕ)(thresholds:List ℕ)(last:Fin n)(k:Fin n→ℕ):Bool:=
  decide (thresholds.getD (mixedIndex (Function.update ext last 1) (Function.update k last 0)) 0≤k last)

def blockInterval {m n:ℕ}(lo hi:Fin n→ℕ)(j:Fin n):Finset (Fin m):=
  univ.filter (fun i=>lo j ≤ i.val ∧ i.val < hi j)

theorem blockInterval_mem {m n:ℕ}(lo hi:Fin n→ℕ)(j:Fin n)(i:Fin m):
    i∈blockInterval lo hi j ↔ lo j ≤ i.val ∧ i.val < hi j:=by simp [blockInterval]

def multiWeightFast {n:ℕ}(m:ℕ)(sizes k:Fin n→ℕ):ℚ:=
  if ∑ i,k i=0 then 0 else (∏ i,(Nat.fast_choose (sizes i) (k i):ℚ))/(Nat.fast_choose m (∑ i,k i):ℚ)

def fastChoiceWeight {n:ℕ}(m:ℕ)(sizes:Fin n→ℕ)(choice:(Fin n→ℕ)→Bool)(k:Fin n→ℕ):ℚ:=
  if choice k then 0 else multiWeightFast m sizes k

def fastIncoming {n:ℕ}(sizes:Fin n→ℕ)(β:(Fin n→ℕ)→ℚ)(j:Fin n)(k:Fin n→ℕ):ℚ:=
  if k j<sizes j then β (Function.update k j (k j+1))*((k j:ℚ)+1)/(((∑ i,k i:ℕ):ℚ)+1) else 0

def fastGrid {n:ℕ}(sizes:Fin n→ℕ):Finset (Fin n→ℕ):=
  Fintype.piFinset (fun j=>range (sizes j+1))

theorem fastGrid_eq {m n:ℕ}(A:Fin n→Finset (Fin m))(sizes:Fin n→ℕ)
    (h:∀ j,(A j).card=sizes j):fastGrid sizes=countGrid A:=by
  simp only [fastGrid,countGrid,h]

def fastX {n:ℕ}(m:ℕ)(sizes:Fin n→ℕ)(choice:(Fin n→ℕ)→Bool)(j:Fin n):ℚ:=
  ∑ k∈fastGrid sizes,if choice k then
    multiWeightFast m sizes k*((k j:ℚ)/sizes j)/((∑ i,k i:ℕ):ℚ) else 0

def fastRank {m n:ℕ}(A:Fin n→Finset (Fin m))(k:Fin n→ℕ)(i:Fin m):ℚ:=
  -- This loop has no dependent proof argument; only the first positive block contributes.
  (List.finRange n).foldr (fun j z=>if k j=0 then z else maxCoeff (A j) (k j) i) 0

def fastY {m n:ℕ}(A:Fin n→Finset (Fin m))(sizes:Fin n→ℕ)(β:(Fin n→ℕ)→ℚ)(i:Fin m):ℚ:=
  ∑ k∈fastGrid sizes,if β k=0 then 0 else β k*multiRank A k i

theorem fastY_correct {m n:ℕ}(A:Fin n→Finset (Fin m))(sizes:Fin n→ℕ)
    (h:∀ j,(A j).card=sizes j)(β:(Fin n→ℕ)→ℚ)(i:Fin m):
    fastY A sizes β i=multiYCut A β i:=by
  unfold fastY multiYCut
  rw [fastGrid_eq A sizes h]
  apply sum_congr rfl
  intro k hk
  by_cases z:β k=0 <;> simp [z]

theorem fastX_correct {m n:ℕ}(A:Fin n→Finset (Fin m))(sizes:Fin n→ℕ)
    (h:∀ j,(A j).card=sizes j)(cover:blockUnion A=univ)
    (dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (choice:(Fin n→ℕ)→Bool)(j:Fin n)(i:Fin m)(hi:i∈A j):
    fastX m sizes choice j=multiXCut A choice i:=by
  unfold fastX multiXCut
  rw [fastGrid_eq A sizes h]
  apply sum_congr rfl
  intro k hk
  have E:(∑ l,if i∈A l then (k l:ℚ)/(A l).card else 0)=(k j:ℚ)/sizes j:=by
    rw [sum_eq_single j]
    · simp [hi,h]
    · intro l hl neq
      have hn:i∉A l:=by intro h';exact disjoint_left.mp (dj neq) h' hi
      simp [hn]
    · simp
  simp only [multiXCell,E,multiWX,multiWeight,multiWeightFast,h,cover,card_univ,Fintype.card_fin]
  cases hc:choice k <;> simp only [hc,if_true,if_false,Bool.false_eq_true,zero_mul,zero_div] <;> split <;> simp_all <;> ring

theorem multiFast_bound {m n:ℕ}{F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin m,B≤F (c i))(sort:Antitone c)
    (A:Fin n→Finset (Fin m))(sizes:Fin n→ℕ)(sz:∀ j,(A j).card=sizes j)
    (dj:Pairwise (fun i j=>Disjoint (A i) (A j)))(cover:blockUnion A=univ)(ane:∀ i,(A i).Nonempty)
    (order:∀ a b,a<b→∀ i∈A a,∀ j∈A b,i≤j)
    (choice:(Fin n→ℕ)→Bool)(β:(Fin n→ℕ)→ℚ)
    (flow:∀ k∈fastGrid sizes,0<∑ i,k i→β k=fastChoiceWeight m sizes choice k+∑ j,fastIncoming sizes β j k)
    (rankBlock:Fin m→Fin n)(rankMem:∀ i,i∈A (rankBlock i))
    (p:Fin n→ℚ)(q:Fin m→ℚ)
    (xp:∀ j,p j=fastX m sizes choice j)(yq:∀ i,q i=fastY A sizes β i):
    (∑ r∈range m,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin m,(p (rankBlock i):ℝ)*deficit F B (c i))+
      (∑ i:Fin m,(q i:ℝ)*surplus F B (c i)):=by
  have FF:∀ k∈countGrid A,0<∑ i,k i→β k=multiWY A choice k+∑ j,multiIncomingQ A β j k:=by
    intro k hk hp
    have H:=flow k (by rw [fastGrid_eq A sizes sz];exact hk) hp
    simpa only [fastChoiceWeight,multiWY,fastIncoming,multiIncomingQ,multiWeightFast,multiWeight,sz,cover,card_univ,Fintype.card_fin] using H
  have H:=multi_count_cut_bound M hF muB act sort A dj cover ane order choice β FF
  simp only [xp,fastX_correct A sizes sz cover dj choice _ _ (rankMem _),yq,fastY_correct A sizes sz] 
  exact H

#print axioms multiFast_bound
end
end StrongAverage
end HeterogeneousSure
end OrderValue
