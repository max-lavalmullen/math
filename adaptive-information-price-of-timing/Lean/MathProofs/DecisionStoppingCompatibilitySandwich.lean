import MathProofs.DecisionStoppingCompatibilityInf
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset
/-- Randomized date benchmark with fixed ex ante date law. If the
uncosted robust value of that experiment is its minimax value, subtract
the deterministic expected fee. The fully adaptive advantage is at most
the cost curve, even when least-favorable laws are incompatible. -/
theorem randomized_date_sandwich {J:Type*} [Nonempty J]
    (v:J→ℕ→ℝ) (c:ℕ→ℝ) (L R:ℝ) (n:ℕ) (C0:c 0=0)
    (BD:BddBelow (Set.range fun q=>∑ i∈range (n+1),compatibilityWeight c L n i*v q i))
    (Upper:∀ q,R≤∑ i∈range (n+1),compatibilityWeight c L n i*v q i)
    (Lower:sInf (Set.range fun q=>∑ i∈range (n+1),compatibilityWeight c L n i*v q i)-
       (∑ i∈range (n+1),compatibilityWeight c L n i*c i)≤R):
    let M:=sInf (Set.range fun q=>∑ i∈range (n+1),compatibilityWeight c L n i*v q i)
    let Γ:=∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i)
    0≤R-(M-Γ) ∧ R-(M-Γ)≤Γ:=by
  dsimp
  have T:R≤sInf (Set.range fun q=>∑ i∈range (n+1),compatibilityWeight c L n i*v q i):=by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q,rfl⟩
    exact Upper q
  rw [compatibility_cost c L n C0] at Lower
  constructor <;> linarith

/-- Finite minimax supplies the lower hypothesis of the preceding theorem:
the net and gross versions have exactly the same maximizing strategies
because the date lottery is independent of the state and observations. This
identity holds for arbitrary ambiguity sets. -/
theorem randomized_date_cost_shift {J:Type*} [Nonempty J]
    (f:J→ℝ) (c:ℕ→ℝ) (L:ℝ) (n:ℕ) (C0:c 0=0) (BD:BddBelow (Set.range f)):
    sInf (Set.range fun j=>f j-(∑ i∈range (n+1),compatibilityWeight c L n i*c i))=
      sInf (Set.range f)-(∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i)):=by
  rw [compatibility_cost c L n C0]
  let g:=∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i)
  have B:BddBelow (Set.range fun j=>f j-g):=by
    obtain ⟨a,H⟩:=BD
    refine ⟨a-g,?_⟩
    rintro _ ⟨j,rfl⟩
    exact sub_le_sub_right (H (Set.mem_range_self j)) _
  apply le_antisymm
  · have H:(sInf (Set.range fun j=>f j-g))+g≤sInf (Set.range f):=by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨j,rfl⟩
      have T:=csInf_le B (Set.mem_range_self j)
      linarith
    linarith
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    exact sub_le_sub_right (csInf_le BD (Set.mem_range_self j)) _

/-- The optimized randomized-date benchmark dominates the cost-weight
lottery; adaptation over that benchmark therefore has the same universal
sharp upper bound, without a Blackwell-join assumption. -/
theorem adaptive_vs_random_date {J:Type*} [Nonempty J]
    (v:J→ℕ→ℝ) (c:ℕ→ℝ) (L R C:ℝ) (n:ℕ) (C0:c 0=0)
    (Upper:∀ q,R≤∑ i∈range (n+1),compatibilityWeight c L n i*v q i)
    (Benchmark:sInf (Set.range fun q=>∑ i∈range (n+1),compatibilityWeight c L n i*v q i)-
      (∑ i∈range (n+1),compatibilityWeight c L n i*c i)≤C)
    (Feasible:C≤R):
    0≤R-C ∧ R-C≤∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i):=by
  have H:R≤sInf (Set.range fun q=>∑ i∈range (n+1),compatibilityWeight c L n i*v q i):=by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q,rfl⟩
    exact Upper q
  rw [compatibility_cost c L n C0] at Benchmark
  constructor <;> linarith

#print axioms adaptive_vs_random_date
#print axioms randomized_date_sandwich
#print axioms randomized_date_cost_shift
end
end DecisionStoppingGeneralPayoff
