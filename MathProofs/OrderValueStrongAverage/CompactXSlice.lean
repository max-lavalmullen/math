import MathProofs.OrderValueStrongAverage.CompactChoice
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

def compactFixedGrid {n:ℕ}(ext:Fin n→ℕ)(l:Fin n)(r:ℕ):Finset (Fin n→ℕ):=
  Fintype.piFinset (fun i=>if i=l then {r} else range (ext i))

theorem compactFixedGrid_eq {n:ℕ}(ext:Fin n→ℕ)(l:Fin n)(r:ℕ)(hr:r<ext l):
    compactFixedGrid ext l r=(compactGrid ext).filter (fun k=>k l=r):=by
  ext k
  simp only [compactFixedGrid,Fintype.mem_piFinset,mem_filter,mem_compactGrid]
  constructor
  · intro h
    have H:k l=r:=by simpa using h l
    refine ⟨?_,H⟩
    intro i
    by_cases e:i=l
    · subst i;rw [H];exact hr
    · simpa [e] using h i
  · rintro ⟨h,E⟩ i
    by_cases e:i=l
    · subst i;simpa using E
    · simpa [e] using h i

def compactXSlice {n:ℕ}(m:ℕ)(sizes ext:Fin n→ℕ)(choice:(Fin n→ℕ)→Bool)(j l:Fin n)(r:ℕ):ℚ:=
  ∑ k∈compactFixedGrid ext l r,if choice k then 0 else
    multiWeightFast m sizes k*((k j:ℚ)/sizes j)/((∑ i,k i:ℕ):ℚ)

theorem compactXNeg_slices {n:ℕ}(m:ℕ)(sizes ext:Fin n→ℕ)(choice:(Fin n→ℕ)→Bool)(j l:Fin n):
    compactXNeg m sizes ext choice j=1-∑ r∈range (ext l),compactXSlice m sizes ext choice j l r:=by
  unfold compactXNeg
  rw [←sum_fiberwise_of_maps_to (s:=compactGrid ext) (t:=range (ext l)) (g:=fun k=>k l) (fun k hk=>mem_range.mpr ((mem_compactGrid ext k).mp hk l))]
  congr 1
  apply sum_congr rfl
  intro r hr
  unfold compactXSlice
  rw [compactFixedGrid_eq ext l r (mem_range.mp hr)]

#print axioms compactFixedGrid_eq
#print axioms compactXNeg_slices
end
end StrongAverage
end HeterogeneousSure
end OrderValue
