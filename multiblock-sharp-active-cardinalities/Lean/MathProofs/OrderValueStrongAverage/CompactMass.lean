import MathProofs.OrderValueStrongAverage.CompactChoice
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

def sliceGrid {n:ℕ}(ext:Fin n→ℕ)(j:Fin n)(t:ℕ):Finset (Fin n→ℕ):=
  Fintype.piFinset (fun l=>if l<j then {0} else if l=j then {t} else range (ext l))

def sliceMass {n:ℕ}(ext:Fin n→ℕ)(entries:List ℚ)(j:Fin n)(t:ℕ):ℚ:=
  if t=0 then 0 else ∑ k∈sliceGrid ext j t,mixedBeta ext entries k

theorem sliceMass_eq {n:ℕ}(ext:Fin n→ℕ)(entries:List ℚ)(pos:∀ l,0<ext l)
    (j:Fin n)(t:ℕ)(ht:t<ext j):
    sliceMass ext entries j t=rankMass ext entries j t:=by
  unfold sliceMass rankMass
  by_cases hz:t=0
  · subst t
    simp only [if_true]
    symm
    apply sum_eq_zero
    intro k hk
    have H:¬(firstActive k j ∧ k j=0):=by intro h;exact (Nat.ne_of_gt h.1.1) h.2
    simp [H]
  · rw [if_neg hz,←sum_filter]
    congr 1
    ext k
    simp only [sliceGrid,Fintype.mem_piFinset,mem_filter,mem_compactGrid]
    constructor
    · intro h
      refine ⟨?_,?_,?_⟩
      · intro l
        have H:=h l
        by_cases e:l<j
        · simp [e] at H
          rw [H]
          exact pos l
        · by_cases ej:l=j
          · subst l
            simp at H
            rwa [H]
          · simpa [e,ej] using H
      · refine ⟨?_,?_⟩
        · have H:=h j
          simp at H
          exact H.symm ▸ Nat.pos_of_ne_zero hz
        · intro l hl
          simpa [hl] using h l
      · simpa using h j
    · rintro ⟨h,ha,he⟩ l
      by_cases e:l<j
      · simp [e,ha.2 l e]
      · by_cases ej:l=j
        · subst l
          simp [he]
        · simpa [e,ej] using h l

#print axioms sliceMass_eq
end
end StrongAverage
end HeterogeneousSure
end OrderValue
