import MathProofs.CorrelationGapBlockZeroData05
import MathProofs.CorrelationGapBlockGridOpt05
import MathProofs.CorrelationGapBlockGridMatrix05
import MathProofs.CorrelationGapBlockCountUniqueness
namespace MathProofs.CorrelationGapBlockGridReduction.Case05
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000
theorem contact_atoms (n:ℕ)(i k l:ℕ)(H:Contact (size n) (center n) (active n) 2 i k l):
    ∃v,(i,k,l)=sortedAtom (counts n) v:=by
  have P0:sortedAtom (counts n) 0=(0,0,active n):=by
    have A:active n≠0:=by unfold active;omega
    simp [sortedAtom,counts,sortTriple,A]
  have P1:sortedAtom (counts n) 1=(size n,size n,size n):=by simp [sortedAtom,counts,sortTriple]
  have P2:sortedAtom (counts n) 2=(center n,center n,center n+1):=by simp [sortedAtom,counts,sortTriple]
  have P3:sortedAtom (counts n) 3=(center n,center n+1,center n+1):=by simp [sortedAtom,counts,sortTriple]
  norm_num [Contact] at H
  rcases H with ⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩
  · exact ⟨0,by rw [P0,A,B,C]⟩
  · exact ⟨1,by rw [P1,A,B,C]⟩
  · exact ⟨2,by rw [P2,A,B,C]⟩
  · exact ⟨3,by rw [P3,A,B,C]⟩
theorem optimal_count_law (n:ℕ)(q:Law (Ground 3 (size n)))
    (hq:IsPI q (fun _=>1/3))(E:expect q coverage=threeOpt (size n)):
    CountLawResult q (counts n) (weights n) (mass n):=by
  have C:=cert n
  have M:=moments n
  have H:RawMassCert (size n) (counts n) (weights n) (mass n):=by
    refine ⟨?_,counts_le n,weight_nonneg n,mass_positive n,M.1,M.2.1,M.2.2.1,M.2.2.2⟩
    unfold size;omega
  have P:0<size n:=by unfold size;omega
  have hd:(featureMatrix (counts n)).det≠0:=by rw [matrix_det];exact C.epos.ne'
  rw [optimum n] at E
  apply count_law_from_support P q hq H hd
  intro S hS
  have Z:=sortedCounts_zero P (coeff n) q hq C.epos (cert_grid C) E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_contact n (sortedBlockCounts S).1 (sortedBlockCounts S).2.1 (sortedBlockCounts S).2.2 B.1 B.2 Z
  exact contact_atoms n _ _ _ R
#print axioms optimal_count_law
end
end MathProofs.CorrelationGapBlockGridReduction.Case05
