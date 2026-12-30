import MathProofs.DecisionStoppingCompatibilityStructure
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset

/-- Compatibility bound for arbitrary (possibly uncountably infinite)
nonempty sets of joint laws. No attainment or compactness is assumed. -/
theorem compatibility_premium_inf {J:Type*} [Nonempty J]
    (v:J→ℕ→ℝ) (r c:ℕ→ℝ) (L B R:ℝ) (n:ℕ)
    (HL:0<L) (CM:∀ i,c i≤c (i+1)) (C0:c 0=0)
    (LB:∀ j i,r i≤v j i)
    (Bnd:∀ i∈range (n+1),r i-c i≤B)
    (Rob:∀ j,R≤∑ i∈range (n+1),compatibilityWeight c L n i*v j i):
    let D:=sInf (Set.range fun j=>∑ i∈range (n+1),compatibilityWeight c L n i*(v j i-r i))
    0≤D ∧ R-B≤(∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i))+D:=by
  classical
  dsimp
  let f (j:J):ℝ:=∑ i∈range (n+1),compatibilityWeight c L n i*(v j i-r i)
  have N:Set.Nonempty (Set.range f):=Set.range_nonempty _
  have P (j:J):0≤f j:=sum_nonneg fun i _=>mul_nonneg
    (compatibility_weight_nonneg c L HL CM n i) (sub_nonneg.mpr (LB j i))
  have T (j:J):R-B≤(∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i))+f j:=by
    have Q:=compatibility_premium (J:=Unit) (fun _=>v j) r c L B R n HL CM C0
      (fun _=>LB j) Bnd (fun _=>Rob j)
    simpa [f] using Q.2
  have Lb: R-B-(∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i))≤sInf (Set.range f):=by
    apply le_csInf N
    rintro _ ⟨j,rfl⟩
    linarith [T j]
  exact ⟨le_csInf N (by rintro _ ⟨j,rfl⟩;exact P j),by linarith⟩

/-- If a law simultaneously minimizes every relevant prefix value, the
compatibility defect disappears even for an infinite collection of laws. -/
theorem compatibility_premium_common {J:Type*} [Nonempty J]
    (v:J→ℕ→ℝ) (r c:ℕ→ℝ) (L B R:ℝ) (n:ℕ)
    (HL:0<L) (CM:∀ i,c i≤c (i+1)) (C0:c 0=0)
    (LB:∀ j i,r i≤v j i)
    (Bnd:∀ i∈range (n+1),r i-c i≤B)
    (Rob:∀ j,R≤∑ i∈range (n+1),compatibilityWeight c L n i*v j i)
    (j:J) (Joint:∀ i∈range (n+1),0<compatibilityWeight c L n i→v j i=r i):
    R-B≤∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i):=by
  have T:=compatibility_premium_inf v r c L B R n HL CM C0 LB Bnd Rob
  dsimp at T
  have BB:BddBelow (Set.range fun j=>∑ i∈range (n+1),compatibilityWeight c L n i*(v j i-r i)):=by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact sum_nonneg fun i _=>mul_nonneg (compatibility_weight_nonneg c L HL CM n i) (sub_nonneg.mpr (LB k i))
  have E:(∑ i∈range (n+1),compatibilityWeight c L n i*(v j i-r i))=0:=by
    apply sum_eq_zero
    intro i hi
    by_cases H:0<compatibilityWeight c L n i
    · simp [Joint i hi H]
    · have Q:compatibilityWeight c L n i=0:=le_antisymm (le_of_not_gt H) (compatibility_weight_nonneg c L HL CM n i)
      simp [Q]
  have D:=csInf_le BB (Set.mem_range_self j)
  rw [E] at D
  linarith [T.2]

#print axioms compatibility_premium_inf
#print axioms compatibility_premium_common
end
end DecisionStoppingGeneralPayoff
